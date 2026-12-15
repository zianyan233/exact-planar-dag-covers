module
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.DeriveFintype
public import Lean.Elab.Tactic.Omega

/-!
Inherited separator ports: proof core for the FOUR-WAY construction.
The input is an abstract ordered hierarchy with local separation, not a
pre-existing collection of shortest route witnesses. Walk weights are real.
No geometric separator theorem or size asymptotic is asserted in this file.
-/
@[expose] public section

namespace InheritedPorts

abbrev Edge (V : Type) := V → V → ℝ → Prop

inductive Walk {V : Type} (G : Edge V) : V → V → ℝ → Prop where
  | nil (u : V) : Walk G u u 0
  | cons {u v z : V} {a b : ℝ} : G u v a → Walk G v z b → Walk G u z (a+b)

variable {V R : Type} {G : Edge V} {u v x y z : V} {a b d : ℝ}

theorem Walk.one (h : G u v d) : Walk G u v d := by
  simpa using Walk.cons h (Walk.nil v)

theorem Walk.append (h : Walk G u v a) (g : Walk G v z b) : Walk G u z (a+b) := by
  induction h with
  | nil => simpa using g
  | cons e _ ih => simpa only [add_assoc] using Walk.cons e (ih g)

def transpose (G : Edge V) : Edge V := fun x y w => G y x w

 theorem transpose_transpose (G : Edge V) : transpose (transpose G) = G := by
  funext x y w
  rfl

theorem Walk.back (h : Walk G u v a) : Walk (transpose G) v u a := by
  induction h with
  | nil => exact Walk.nil _
  | @cons x y z c t e _ ih =>
      have hxy : Walk (transpose G) y x c := Walk.one e
      rw [add_comm c t]
      exact ih.append hxy

def Best (G : Edge V) (u v : V) (d : ℝ) : Prop :=
  Walk G u v d ∧ ∀ t, Walk G u v t → d ≤ t

theorem best_parts (h : Best G u z (a+b)) (p : Walk G u v a) (q : Walk G v z b) :
    Best G u v a ∧ Best G v z b := by
  refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · intro c hc
    have hh := h.2 _ (hc.append q)
    exact le_of_add_le_add_right hh
  · intro c hc
    have hh := h.2 _ (p.append hc)
    exact le_of_add_le_add_left hh

def Touch (G : Edge V) (x y : V) : Prop := ∃ t, G x y t ∨ G y x t

def Gate (G : Edge V) (A B : V → Prop) : Prop :=
  ∀ x y, A x → ¬ A y → Touch G x y → B x

/-- First exit, or the final vertex if the entire walk stays inside. -/
theorem first_exit {A B : V → Prop} (h : Gate G A B) (p : Walk G u v d) :
    A u → (A v → B v) →
    ∃ x a b, A x ∧ B x ∧ Walk G u x a ∧ Walk G x v b ∧ d = a+b := by
  induction p with
  | nil w =>
      intro hu hv
      exact ⟨w, 0, 0, hu, hv hu, .nil _, .nil _, (zero_add _).symm⟩
  | @cons w y z c t e tail ih =>
      intro hu hv
      by_cases hy : A y
      · obtain ⟨x, f, g, ax, bx, py, pz, eq⟩ := ih hy hv
        exact ⟨x, c+f, g, ax, bx, .cons e py, pz, by rw [eq, add_assoc]⟩
      · exact ⟨w, 0, c+t, hu, h w y hu hy ⟨c, Or.inl e⟩, .nil _, .cons e tail,
          (zero_add _).symm⟩

/-- Last entry, importantly for a globally shortest path, not just a
walk constrained to the immediate parent region. -/
theorem last_entry {A B : V → Prop} (h : Gate G A B) (p : Walk G u v d)
    (hv : A v) (hu : A u → B u) :
    ∃ x a b, A x ∧ B x ∧ Walk G u x a ∧ Walk G x v b ∧ d = a+b := by
  have ht : Gate (transpose G) A B := by
    intro s t hs hn had
    obtain ⟨w, hw⟩ := had
    apply h s t hs hn
    rcases hw with e | e
    · exact ⟨w, Or.inr e⟩
    · exact ⟨w, Or.inl e⟩
  obtain ⟨x, c, t, hx, bx, s, f, eq⟩ := first_exit ht p.back hv hu
  have p1 : Walk G u x t := by simpa only [transpose_transpose] using f.back
  have p2 : Walk G x v c := by simpa only [transpose_transpose] using s.back
  exact ⟨x, t, c, hx, bx, p1, p2, eq.trans (add_comm _ _)⟩

/-- Take the first exit in one side, and then the last entry in the
remaining suffix. This handles overlap without assuming there is a
unique separator crossing. -/
theorem cross_split {A B P Q : V → Prop}
    (ha : Gate G A P) (hb : Gate G B Q)
    (shared : ∀ x, A x → B x → P x ∧ Q x)
    (hu : A u) (hv : B v) (m : Best G u v d) :
    ∃ x y a b c, P x ∧ Q y ∧ Best G u x a ∧ Best G x y b ∧
      Best G y v c ∧ d = a+(b+c) := by
  obtain ⟨x, f, t, ax, px, l, r, eq⟩ :=
    first_exit ha m.1 hu (fun av => (shared v av hv).1)
  have h0 : Best G u v (f+t) := eq ▸ m
  obtain ⟨ml, mr⟩ := best_parts h0 l r
  obtain ⟨y, g, h, _, qy, p, s, eq'⟩ :=
    last_entry hb r hv (fun bx => (shared x ax bx).2)
  have h1 : Best G x v (g+h) := eq' ▸ mr
  obtain ⟨mp, ms⟩ := best_parts h1 p s
  exact ⟨x, y, f, g, h, px, qy, ml, mp, ms, by rw [eq, eq']⟩

/-- Each tree node is an occurrence, not its possibly overlapping set.
The rank intervals may also contain unused positions for empty owners.
The 'divide' field is the ordinary lowest-common-ancestor property of
an ordered hierarchy, and contains no metric or network assumptions. -/
structure Frame (V R : Type) where
  mem : R → V → Prop
  port : R → V → Prop
  owns : R → V → Prop
  leaf : R → Prop
  child : R → R → Prop
  earlier : R → R → Prop
  height : R → ℕ
  cap : ℕ
  lo : R → ℤ
  hi : R → ℤ
  rank : V → ℤ
  inj : Function.Injective rank
  bounded : ∀ r, height r ≤ cap
  rise : ∀ c r, child c r → height c < height r
  parent : ∀ c, (∀ x, mem c x) ∨ ∃ r, child c r
  nested : ∀ c r, child c r → ∀ x, mem c x → mem r x
  inherit_port : ∀ c r, child c r → ∀ x, mem c x → port r x → port c x
  owned : ∀ r x, owns r x → mem r x
  descend : ∀ r x, ¬ leaf r → owns r x → ∃ c, child c r ∧ owns c x
  shared : ∀ c e, earlier c e → ∀ x, mem c x → mem e x → port c x ∧ port e x
  owner_rank : ∀ r x, owns r x → lo r ≤ rank x ∧ rank x ≤ hi r
  nested_rank : ∀ c r, child c r → lo r ≤ lo c ∧ hi c ≤ hi r
  across_rank : ∀ c e, earlier c e → hi c < lo e
  divide : ∀ u v, rank u < rank v →
    (∃ r, leaf r ∧ owns r u ∧ owns r v) ∨
    (∃ c e, earlier c e ∧ owns c u ∧ owns e v)

variable {T : Frame V R}

/-- All geometry is local: an edge *inside the parent* exiting a
child begins at a port. No external-edge invariant is assumed. -/
def Local (G : Edge V) (T : Frame V R) : Prop :=
  ∀ c r, T.child c r → ∀ x y,
    T.mem c x → T.mem r y → ¬ T.mem c y → Touch G x y → T.port c x

/-- Concrete two-cut description. 'none' is a deleted separator
vertex. An unmarked cell is identified by its pair of boolean sides.
The first and second cuts need not be embedded, connected, or nested. -/
structure TwoCuts (G : Edge V) (T : Frame V R) where
  left : R → V → Option Bool
  right : R → V → Option Bool
  code : R → Bool × Bool
  apartL : ∀ r x y, T.mem r x → T.mem r y → Touch G x y →
    left r x = none ∨ left r y = none ∨ left r x = left r y
  apartR : ∀ r x y, T.mem r x → T.mem r y → Touch G x y →
    right r x = none ∨ right r y = none ∨ right r x = right r y
  cell : ∀ c r, T.child c r → ∀ x, T.mem c x ↔
    T.mem r x ∧ ((left r x = none ∨ right r x = none) ∨
      (left r x = some (code c).1 ∧ right r x = some (code c).2))
  marked : ∀ c r, T.child c r → ∀ x, T.mem r x →
    (left r x = none ∨ right r x = none) → T.port c x

theorem local_of_cuts (K : TwoCuts G T) : Local G T := by
  intro c r h x y hx hy outside adj
  obtain ⟨mx, kind⟩ := (K.cell c r h x).mp hx
  by_cases hz : K.left r x = none ∨ K.right r x = none
  · exact K.marked c r h x mx hz
  have side := kind.resolve_left hz
  exfalso
  apply outside
  refine (K.cell c r h y).mpr ⟨hy, ?_⟩
  rcases K.apartL r x y mx hy adj with hx0 | hy0 | hxy
  · exact False.elim (hz (Or.inl hx0))
  · exact Or.inl (Or.inl hy0)
  rcases K.apartR r x y mx hy adj with hx0 | hy0 | hxy'
  · exact False.elim (hz (Or.inr hx0))
  · exact Or.inl (Or.inr hy0)
  exact Or.inr ⟨hxy.symm.trans side.1, hxy'.symm.trans side.2⟩

theorem global_gate (ht : Local G T) (c : R) : Gate G (T.mem c) (T.port c) := by
  suffices h : ∀ n : ℕ, ∀ s, T.cap ≤ T.height s + n →
      Gate G (T.mem s) (T.port s) from h T.cap c (by omega)
  intro n
  induction n with
  | zero =>
      intro s bnd
      rcases T.parent s with root | ⟨r, chr⟩
      · intro x y _ hn _
        exact False.elim (hn (root y))
      · have h₁ := T.bounded r
        have h₂ := T.rise s r chr
        omega
  | succ n ih =>
      intro s bnd x y hx hy e
      rcases T.parent s with root | ⟨r, chr⟩
      · exact False.elim (hy (root y))
      · by_cases hr : T.mem r y
        · exact ht s r chr x y hx hr hy e
        · have h₂ := T.rise s r chr
          exact T.inherit_port s r chr x hx
            (ih r (by omega) x y (T.nested s r chr x hx) hr e)

inductive Node (V R : Type) where
  | term (v : V)
  | recv (v : V)
  | up (r : R) (v : V)
  | down (r : R) (v : V)
  deriving Fintype

def label : Node V R → V
  | .term x | .recv x | .up _ x | .down _ x => x

/-- The exact seven kinds of arcs; impossible distances produce no wire. -/
inductive Wire (G : Edge V) (T : Frame V R) : Node V R → Node V R → ℝ → Prop where
  | seedU (r : R) (u x : V) (d : ℝ) :
      T.leaf r → T.owns r u → T.port r x → Best G u x d →
      Wire G T (.term u) (.up r x) d
  | emitD (r : R) (x u : V) (d : ℝ) :
      T.leaf r → T.port r x → T.owns r u → Best G x u d →
      Wire G T (.down r x) (.term u) d
  | insideL (r : R) (u v : V) (d : ℝ) :
      T.leaf r → T.owns r u → T.owns r v → T.rank u < T.rank v → Best G u v d →
      Wire G T (.term u) (.recv v) d
  | atL (u : V) : Wire G T (.recv u) (.term u) 0
  | riseU (c r : R) (x y : V) (d : ℝ) :
      T.child c r → T.port c x → T.port r y → Best G x y d →
      Wire G T (.up c x) (.up r y) d
  | dropD (c r : R) (y x : V) (d : ℝ) :
      T.child c r → T.port r y → T.port c x → Best G y x d →
      Wire G T (.down r y) (.down c x) d
  | bridgeUD (c e : R) (x y : V) (d : ℝ) :
      T.earlier c e → T.port c x → T.port e y → Best G x y d →
      Wire G T (.up c x) (.down e y) d

theorem wire_realizes {i j : Node V R} (e : Wire G T i j d) :
    Walk G (label i) (label j) d := by
  cases e with
  | seedU _ _ _ _ _ _ _ m => exact m.1
  | emitD _ _ _ _ _ _ _ m => exact m.1
  | insideL _ _ _ _ _ _ _ _ m => exact m.1
  | atL _ => exact .nil _
  | riseU _ _ _ _ _ _ _ _ m => exact m.1
  | dropD _ _ _ _ _ _ _ _ m => exact m.1
  | bridgeUD _ _ _ _ _ _ _ _ m => exact m.1

theorem expands {i j : Node V R} (p : Walk (Wire G T) i j d) :
    Walk G (label i) (label j) d := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact (wire_realizes e).append ih

def gap (T : Frame V R) : ℤ := 2 * (T.cap : ℤ) + 3

def clock (T : Frame V R) : Node V R → ℤ
  | .term x => gap T * T.rank x
  | .recv x => gap T * T.rank x - 1
  | .up r _ => gap T * T.hi r + (T.height r : ℤ) + 1
  | .down r _ => gap T * T.lo r - (T.height r : ℤ) - 1

theorem gap_pos (T : Frame V R) : 0 < gap T := by
  unfold gap
  omega

theorem gap_step (T : Frame V R) {x y : ℤ} (h : x < y) :
    gap T * x + gap T ≤ gap T * y := by
  calc
    _ = gap T * (x+1) := by rw [mul_add, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (gap_pos T).le

theorem clock_strict {i j : Node V R} (e : Wire G T i j d) :
    clock T i < clock T j := by
  have hgap : gap T = 2 * (T.cap : ℤ) + 3 := rfl
  cases e with
  | seedU r u x w _ ho _ _ =>
      have h := mul_le_mul_of_nonneg_left (T.owner_rank r u ho).2 (gap_pos T).le
      simp only [clock]
      omega
  | emitD r x u w _ _ ho _ =>
      have h := mul_le_mul_of_nonneg_left (T.owner_rank r u ho).1 (gap_pos T).le
      simp only [clock]
      omega
  | insideL r u v w _ _ _ hr _ =>
      have h := gap_step T hr
      simp only [clock]
      omega
  | atL x =>
      simp only [clock]
      omega
  | riseU c r x y w hc _ _ _ =>
      have h := mul_le_mul_of_nonneg_left (T.nested_rank c r hc).2 (gap_pos T).le
      have h' := T.rise c r hc
      simp only [clock]
      omega
  | dropD c r x y w hc _ _ _ =>
      have h := mul_le_mul_of_nonneg_left (T.nested_rank c r hc).1 (gap_pos T).le
      have h' := T.rise c r hc
      simp only [clock]
      omega
  | bridgeUD c r x y w hcr _ _ _ =>
      have h := gap_step T (T.across_rank c r hcr)
      have h₁ := T.bounded c
      have h₂ := T.bounded r
      simp only [clock]
      omega

theorem clock_weak {i j : Node V R} (p : Walk (Wire G T) i j d) :
    clock T i ≤ clock T j := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => exact (clock_strict e).le.trans ih

theorem no_cycle {i j : Node V R} (e : Wire G T i j a)
    (tail : Walk (Wire G T) j i b) : False :=
  (not_lt_of_ge (clock_weak tail)) (clock_strict e)

theorem terminal_order (p : Walk (Wire G T) (.term u) (.term v) d) :
    T.rank u ≤ T.rank v := by
  by_contra b
  have h := gap_step T (lt_of_not_ge b)
  have g := gap_pos T
  have z := clock_weak p
  simp only [clock] at z
  omega

/-- The inductive access assertion is proved at every port of the
region, in both directions independently. -/
def Access (G : Edge V) (T : Frame V R) (r : R) : Prop :=
  ∀ u x, T.owns r u → T.port r x →
    (∀ d, Best G u x d → Walk (Wire G T) (.term u) (.up r x) d) ∧
    (∀ d, Best G x u d → Walk (Wire G T) (.down r x) (.term u) d)

theorem access (ht : Local G T) (r : R) : Access G T r := by
  have base : ∀ s, T.leaf s → Access G T s := by
    intro s hs u x hu hx
    constructor
    · intro w m
      exact Walk.one (.seedU s u x w hs hu hx m)
    · intro w m
      exact Walk.one (.emitD s x u w hs hx hu m)
  suffices h : ∀ n : ℕ, ∀ s, T.height s ≤ n → Access G T s from
    h (T.height r) r le_rfl
  intro n
  induction n with
  | zero =>
      intro s h
      by_cases hs : T.leaf s
      · exact base s hs
      intro u x hu _
      obtain ⟨c, hc, _⟩ := T.descend s u hs hu
      have h₁ := T.rise c s hc
      omega
  | succ n ih =>
      intro s h
      by_cases hs : T.leaf s
      · exact base s hs
      intro u x hu hx
      obtain ⟨c, hc, ou⟩ := T.descend s u hs hu
      have h₁ := T.rise c s hc
      have lower_access := ih c (by omega)
      have inc : T.mem c u := T.owned c u ou
      have endpt : T.mem c x → T.port c x :=
        fun inside => T.inherit_port c s hc x inside hx
      constructor
      · intro w m
        obtain ⟨p, f, t, _, hp, l, a, eq⟩ :=
          first_exit (global_gate ht c) m.1 inc endpt
        have mw : Best G u x (f+t) := eq ▸ m
        obtain ⟨ml, ma⟩ := best_parts mw l a
        have fwd := (lower_access u p ou hp).1 f ml
        rw [eq]
        exact fwd.append (Walk.one (.riseU c s p x t hc hp hx ma))
      · intro w m
        obtain ⟨p, f, t, _, hp, l, a, eq⟩ :=
          last_entry (global_gate ht c) m.1 inc endpt
        have mw : Best G x u (f+t) := eq ▸ m
        obtain ⟨ml, ma⟩ := best_parts mw l a
        have revpath := (lower_access u p ou hp).2 t ma
        rw [eq]
        have link : Wire G T (.down s x) (.down c p) f := .dropD c s x p f hc hx hp ml
        exact Walk.cons link revpath

theorem ordered_exact (ht : Local G T) (hord : T.rank u < T.rank v)
    (m : Best G u v d) : Best (Wire G T) (.term u) (.term v) d := by
  refine ⟨?_, fun t p => m.2 t (expands p)⟩
  rcases T.divide u v hord with ⟨r, hl, hu, hv⟩ | ⟨c, e, he, hu, hv⟩
  · have w : Wire G T (.term u) (.recv v) d := .insideL r u v d hl hu hv hord m
    have g : Wire G T (.recv v) (.term v) 0 := .atL v
    simpa using Walk.cons w (Walk.one g)
  · obtain ⟨x, y, f, g, k, hx, hy, m₁, m₂, m₃, eq⟩ :=
      cross_split (global_gate ht c) (global_gate ht e) (T.shared c e he)
        (T.owned c u hu) (T.owned e v hv) m
    have p := (access ht c u x hu hx).1 f m₁
    have q := (access ht e v y hv hy).2 k m₃
    have w : Wire G T (.up c x) (.down e y) g := .bridgeUD c e x y g he hx hy m₂
    rw [eq]
    exact p.append (Walk.cons w q)

/-- Reverse the terminal and sibling orders, not the graph distances. -/
def Frame.reverse (T : Frame V R) : Frame V R where
  mem := T.mem
  port := T.port
  owns := T.owns
  leaf := T.leaf
  child := T.child
  earlier := fun c e => T.earlier e c
  height := T.height
  cap := T.cap
  lo := fun r => -T.hi r
  hi := fun r => -T.lo r
  rank := fun u => -T.rank u
  inj := by
    intro u v h
    apply T.inj
    change -T.rank u = -T.rank v at h
    omega
  bounded := T.bounded
  rise := T.rise
  parent := T.parent
  nested := T.nested
  inherit_port := T.inherit_port
  owned := T.owned
  descend := T.descend
  shared := by
    intro c e h x hc he
    have h₁ := T.shared e c h x he hc
    exact ⟨h₁.2, h₁.1⟩
  owner_rank := by
    intro r u h
    have he := T.owner_rank r u h
    exact ⟨neg_le_neg he.2, neg_le_neg he.1⟩
  nested_rank := by
    intro c r h
    have he := T.nested_rank c r h
    exact ⟨neg_le_neg he.2, neg_le_neg he.1⟩
  across_rank := by
    intro c e h
    exact neg_lt_neg (T.across_rank e c h)
  divide := by
    intro u v h
    change -T.rank u < -T.rank v at h
    rcases T.divide v u (by omega) with ⟨r, hl, hv, hu⟩ | ⟨c, e, he, hv, hu⟩
    · exact Or.inl ⟨r, hl, hu, hv⟩
    · exact Or.inr ⟨e, c, he, hu, hv⟩

theorem two_exact (ht : Local G T) (m : Best G u v d) :
    Best (Wire G T) (.term u) (.term v) d ∨
      Best (Wire G T.reverse) (.term u) (.term v) d := by
  rcases lt_trichotomy (T.rank u) (T.rank v) with h | h | h
  · exact Or.inl (ordered_exact ht h m)
  · have uv := T.inj h
    subst v
    have lo := m.2 0 (.nil _)
    have hi := m.2 _ (m.1.append m.1)
    have hi' : d + 0 ≤ d + d := by simpa only [add_zero] using hi
    have hz : d = 0 := le_antisymm lo (le_of_add_le_add_left hi')
    subst d
    exact Or.inl ⟨.nil _, fun t p => m.2 t (expands p)⟩
  · have back : Local G T.reverse := ht
    have h' : T.reverse.rank u < T.reverse.rank v := neg_lt_neg h
    exact Or.inr (ordered_exact back h' m)

theorem unreachable (T : Frame V R) (h : ∀ t, ¬ Walk G u v t) (w : ℝ) :
    ¬ Walk (Wire G T) (.term u) (.term v) w ∧
      ¬ Walk (Wire G T.reverse) (.term u) (.term v) w :=
  ⟨fun p => h w (expands p), fun p => h w (expands p)⟩

/-- Restrict to actual port labels; the ambient Node type also
contains isolated dummy copies for all other (r,v). -/
def Active (T : Frame V R) : Node V R → Prop
  | .term _ | .recv _ => True
  | .up r x | .down r x => T.port r x

abbrev Used (T : Frame V R) := {i : Node V R // Active T i}

theorem wire_active {i j : Node V R} (w : Wire G T i j d) :
    Active T i ∧ Active T j := by
  cases w <;> simp only [Active] <;> constructor <;> first | assumption | trivial

def small (G : Edge V) (T : Frame V R) : Edge (Used T) :=
  fun i j d => Wire G T i.val j.val d

def terminal (T : Frame V R) (x : V) : Used T := ⟨.term x, True.intro⟩

theorem small_up {i j : Node V R} (w : Walk (Wire G T) i j d) :
    ∀ (hi : Active T i) (hj : Active T j),
      Walk (small G T) ⟨i, hi⟩ ⟨j, hj⟩ d := by
  induction w with
  | nil =>
      intro hi hj
      exact .nil _
  | @cons i j k f t e _ ih =>
      intro hi hk
      have hj := (wire_active e).2
      have step : small G T ⟨i,hi⟩ ⟨j,hj⟩ f := e
      exact .cons step (ih hj hk)

theorem small_down {i j : Used T} (w : Walk (small G T) i j d) :
    Walk (Wire G T) i.val j.val d := by
  induction w with
  | nil => exact .nil _
  | @cons x y z a b e _ ih =>
      have edge : Wire G T x.val y.val a := e
      exact .cons edge ih

theorem small_no_cycle {i j : Used T} (e : small G T i j a)
    (w : Walk (small G T) j i b) : False :=
  no_cycle (T := T) (G := G) (i := i.val) (j := j.val) (a := a) e (small_down w)

theorem small_best (h : Best (Wire G T) (.term u) (.term v) d) :
    Best (small G T) (terminal T u) (terminal T v) d :=
  ⟨small_up h.1 True.intro True.intro, fun w p => h.2 w (small_down p)⟩

theorem small_two_exact (ht : Local G T) (m : Best G u v d) :
    Best (small G T) (terminal T u) (terminal T v) d ∨
      Best (small G T.reverse) (terminal T.reverse u) (terminal T.reverse v) d := by
  rcases two_exact ht m with h | h
  · exact Or.inl (small_best h)
  · exact Or.inr (small_best h)

theorem cover_from_cuts (K : TwoCuts G T) (m : Best G u v d) :
    Best (small G T) (terminal T u) (terminal T v) d ∨
      Best (small G T.reverse) (terminal T.reverse u) (terminal T.reverse v) d :=
  small_two_exact (local_of_cuts K) m

theorem small_reachable {T : Frame V R} (w : Walk (small G T) (terminal T u)
    (terminal T v) d) : Walk G u v d := expands (small_down w)

abbrev Code (T : Frame V R) := Bool × (V ⊕ (Σ r : R, {x : V // T.port r x}))

def decode (T : Frame V R) : Code T → Used T
  | (false, .inl x) => ⟨.term x, True.intro⟩
  | (true, .inl x) => ⟨.recv x, True.intro⟩
  | (false, .inr ⟨r, x⟩) => ⟨.up r x.val, x.property⟩
  | (true, .inr ⟨r, x⟩) => ⟨.down r x.val, x.property⟩

theorem decode_surjective (T : Frame V R) : Function.Surjective (decode T) := by
  rintro ⟨n, hn⟩
  cases n with
  | term v => exact ⟨(false, .inl v), rfl⟩
  | recv v => exact ⟨(true, .inl v), rfl⟩
  | up r v => exact ⟨(false, .inr ⟨r, ⟨v,hn⟩⟩), rfl⟩
  | down r v => exact ⟨(true, .inr ⟨r, ⟨v,hn⟩⟩), rfl⟩

theorem vertex_count (T : Frame V R) [Fintype V] [Fintype R]
    [DecidablePred (Active T)] [∀ r, DecidablePred (T.port r)] :
    Fintype.card (Used T) ≤
      2 * (Fintype.card V + ∑ r : R, Fintype.card {x : V // T.port r x}) := by
  classical
  have h := Fintype.card_le_of_surjective (decode T) (decode_surjective T)
  simpa [Code, Fintype.card_sigma] using h

end InheritedPorts
