module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Core correctness of the weighted networks. Planarity, the separator
hierarchy, persistence and size are handled in the written proof.
-/
namespace Lane01

abbrev WeightedRel (V : Type) := V → V → ℝ → Prop

inductive Walk {V : Type} (E : WeightedRel V) : V → V → ℝ → Prop where
  | nil (u : V) : Walk E u u 0
  | cons {u v x : V} {a b : ℝ} :
      E u v a → Walk E v x b → Walk E u x (a + b)

theorem Walk.append {V : Type} {E : WeightedRel V} {u v x : V} {a b : ℝ}
    (ha : Walk E u v a) (hb : Walk E v x b) : Walk E u x (a+b) := by
  induction ha with
  | nil => simpa using hb
  | cons he _ ih =>
    simpa only [add_assoc] using Walk.cons he (ih hb)

theorem walk_expands {V : Type} {G E : WeightedRel V}
    (h : ∀ u v d, E u v d → Walk G u v d) {u v : V} {d : ℝ}
    (p : Walk E u v d) : Walk G u v d := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact (h _ _ _ e).append ih

theorem walk_strict_or_empty {V : Type} {E : WeightedRel V} (rank : V → ℕ)
    (h : ∀ u v d, E u v d → rank u < rank v) {u v : V} {d : ℝ}
    (p : Walk E u v d) : (u = v ∧ d = 0) ∨ rank u < rank v := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons he _ ih =>
    right
    rcases ih with ⟨rfl, _⟩ | hlt
    · exact h _ _ _ he
    · exact lt_trans (h _ _ _ he) hlt

/-- A nonempty terminal walk has a first edge: an actual directed
terminal circuit contradicts the strict order even at zero weight. -/
theorem nonempty_walk_strict {V : Type} {E : WeightedRel V} (rank : V → ℕ)
    (h : ∀ u v d, E u v d → rank u < rank v) {u v x : V} {a b : ℝ}
    (e : E u v a) (tail : Walk E v x b) : rank u < rank x := by
  rcases walk_strict_or_empty rank h tail with ⟨rfl, _⟩ | hlt
  · exact h _ _ _ e
  · exact lt_trans (h _ _ _ e) hlt

/-- In the overlapping prefix/suffix case, the start index of
the suffix lies in both windows. Prefix and suffix can meet there. -/
theorem overlap_port_index {i j k : ℕ} (hji : j ≤ i) (hik : i ≤ k) :
    ∃ p, p ≤ i ∧ j ≤ p ∧ p ≤ k := by
  exact ⟨j, hji, le_rfl, le_trans hji hik⟩

def Minimum {V : Type} (E : WeightedRel V) (u v : V) (d : ℝ) : Prop :=
  Walk E u v d ∧ ∀ e, Walk E u v e → d ≤ e

def Cross {V : Type} (P Q : V → Prop) (L G R : WeightedRel V) :
    WeightedRel V := fun u v d =>
      ∃ p q a b c, P p ∧ Q q ∧ Walk L u p a ∧ Walk G p q b ∧
        Walk R q v c ∧ d = (a+b)+c

theorem cross_expands {V : Type} {P Q : V → Prop} {L G R : WeightedRel V}
    (hL : ∀ u v d, L u v d → G u v d) (hR : ∀ u v d, R u v d → G u v d)
    {u v : V} {d : ℝ} (h : Cross P Q L G R u v d) : Walk G u v d := by
  obtain ⟨p, q, a, b, c, _, _, pl, pg, pr, rfl⟩ := h
  exact ((walk_expands (fun x y z e => by
    have w := Walk.cons (hL x y z e) (Walk.nil y)
    simpa using w) pl).append pg).append
    (walk_expands (fun x y z e => by
      have w := Walk.cons (hR x y z e) (Walk.nil y)
      simpa using w) pr)

/-- Given the ordered cross witness, it is safe to use the independently
computed minimum for each of the three pieces. -/
theorem cross_shortest {V : Type} {P Q : V → Prop} {L G R : WeightedRel V}
    {u p q v : V} {a b c x y z : ℝ}
    (hp : P p) (hq : Q q)
    (hL : ∀ s t d, L s t d → G s t d) (hR : ∀ s t d, R s t d → G s t d)
    (h : Minimum G u v ((a+b)+c))
    (pl : Walk L u p a) (pg : Walk G p q b) (pr : Walk R q v c)
    (ml : Minimum L u p x) (mg : Minimum G p q y) (mr : Minimum R q v z) :
    Cross P Q L G R u v ((x+y)+z) ∧ (x+y)+z = (a+b)+c := by
  have hc := (show Cross P Q L G R u v ((x+y)+z) from
    ⟨p,q,x,y,z,hp,hq,ml.1,mg.1,mr.1,rfl⟩)
  exact ⟨hc, le_antisymm (add_le_add (add_le_add (ml.2 _ pl) (mg.2 _ pg)) (mr.2 _ pr))
    (h.2 _ (cross_expands hL hR hc))⟩

/-- Terminal reachability after gluing is exactly the union of the two
sets of realizable walks as far as their minimum weight is concerned. -/
theorem two_order_exact {V : Type} (G F B : WeightedRel V) (rank : V → ℕ)
    (hi : Function.Injective rank)
    (hF : ∀ u v d, F u v d → Walk G u v d)
    (hB : ∀ u v d, B u v d → Walk G u v d)
    (coverF : ∀ u v d, rank u < rank v → Minimum G u v d → F u v d)
    (coverB : ∀ u v d, rank v < rank u → Minimum G u v d → B u v d)
    (diag : ∀ u, Minimum G u u 0) (u v : V) (d : ℝ)
    (hd : Minimum G u v d) :
    (Walk F u v d ∨ Walk B u v d) ∧
    (∀ w, (Walk F u v w ∨ Walk B u v w) → d ≤ w) := by
  constructor
  · rcases lt_trichotomy (rank u) (rank v) with lt | eq | gt
    · left
      simpa using Walk.cons (coverF _ _ _ lt hd) (Walk.nil v)
    · have he : u = v := hi eq
      subst v
      have hz : d = 0 := le_antisymm (hd.2 _ (.nil u)) ((diag u).2 _ hd.1)
      subst d
      exact Or.inl (.nil _)
    · right
      simpa using Walk.cons (coverB _ _ _ gt hd) (Walk.nil v)
  · intro w hw
    exact hd.2 w (hw.elim (walk_expands hF) (walk_expands hB))

/-- If every edge has nonnegative fake count, zero total fake count
is equivalent to passing every edge through the pruning filter. -/
theorem prune_zero (cost : List ℕ) :
    cost.sum = 0 ↔ ∀ x ∈ cost, x = 0 := by
  induction cost with
  | nil => simp
  | cons a as ih => simp [Nat.add_eq_zero_iff, ih]

/-- A route in a normalized immutable rope telescopes to its leaf label,
relative to the minimum held by its owning root. -/
inductive Labels where
  | token (d : ℝ)
  | fork (d : ℝ) (l r : Labels)

def Labels.minLabel : Labels → ℝ
  | .token d | .fork d _ _ => d

inductive Select : Labels → ℝ → ℝ → Prop where
  | token (d : ℝ) : Select (.token d) d 0
  | left (m : ℝ) {l r : Labels} {d c : ℝ} :
      Select l d c → Select (.fork m l r) d (l.minLabel - m + c)
  | right (m : ℝ) {l r : Labels} {d c : ℝ} :
      Select r d c → Select (.fork m l r) d (r.minLabel - m + c)

theorem normalized_rope_telescopes (t : Labels) (d c : ℝ)
    (h : Select t d c) : t.minLabel + c = d := by
  induction h with
  | token d => simp [Labels.minLabel]
  | left m hl ih =>
    simpa only [Labels.minLabel, ← add_assoc, add_sub_cancel] using ih
  | right m hr ih =>
    simpa only [Labels.minLabel, ← add_assoc, add_sub_cancel] using ih

end Lane01
