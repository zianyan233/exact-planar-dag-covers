module
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
Finite budget calculation for the inherited-port construction.
This file does not assume the desired global square bound. It derives
it from the two local cardinality balances and the overlap identity.
-/
@[expose] public section

namespace InheritedPorts

variable {R : Type}

theorem four_cell_budget (I : Finset R) (a : R → ℝ) (b s : ℝ)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (card : I.card ≤ 4)
    (ha : ∀ i ∈ I, 0 ≤ a i)
    (bound : ∀ i ∈ I, 3*a i ≤ 2*b)
    (total : (∑ i ∈ I, a i) ≤ b) :
    6 * (∑ i ∈ I, (a i+s)^2) ≤ 5*b^2+60*s^2 := by
  have hsq : (∑ i ∈ I, (a i)^2) ≤ (2*b/3)*b := by
    calc
      _ ≤ ∑ i ∈ I, (2*b/3)*a i := by
        apply Finset.sum_le_sum
        intro i hi
        have h : a i ≤ 2*b/3 := by linarith only [bound i hi]
        rw [sq]
        exact mul_le_mul_of_nonneg_right h (ha i hi)
      _ = (2*b/3)*(∑ i ∈ I, a i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left total (by positivity)
  have e : (∑ i ∈ I, (a i+s)^2) =
      (∑ i ∈ I, (a i)^2) + 2*(∑ i ∈ I, a i)*s + (I.card : ℝ)*s^2 := by
    simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have cs : (I.card : ℝ) ≤ 4 := by exact_mod_cast card
  have ec := mul_le_mul_of_nonneg_right cs (sq_nonneg s)
  have et := mul_le_mul_of_nonneg_right total hs
  rw [e]
  linarith only [hsq, ec, et, sq_nonneg (b-6*s)]

/-- One incoming edge per nonzero charge suffices. -/
theorem count_charges [Fintype R] (kids : R → Finset R)
    (cost : R → R → ℝ) (charge : R → ℝ)
    (pos : ∀ r c, 0 ≤ cost r c)
    (incoming : ∀ c, charge c ≠ 0 → ∃ r, c ∈ kids r ∧ charge c ≤ cost r c) :
    (∑ c : R, charge c) ≤ ∑ r : R, ∑ c ∈ kids r, cost r c := by
  classical
  let f : R → R → ℝ := fun c r => if c ∈ kids r then cost r c else 0
  calc
    _ ≤ ∑ c : R, ∑ r : R, f c r := by
      apply Finset.sum_le_sum
      intro c _
      have ge : ∀ r ∈ (Finset.univ : Finset R), 0 ≤ f c r := by
        intro r _
        unfold f
        split
        · exact pos r c
        · exact le_rfl
      by_cases h : charge c = 0
      · rw [h]
        exact Finset.sum_nonneg ge
      obtain ⟨p, hp, le⟩ := incoming c h
      calc
        _ ≤ f c p := by simpa [f, hp] using le
        _ ≤ _ := Finset.single_le_sum ge (Finset.mem_univ p)
    _ = ∑ r : R, ∑ c : R, f c r := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have eq : (Finset.univ.filter (fun c => c ∈ kids r)) = kids r := by
        ext x
        simp
      unfold f
      rw [← Finset.sum_filter, eq]

theorem count_boundaries [Fintype R] (kids : R → Finset R) (b : R → ℝ)
    (incoming : ∀ c, b c ≠ 0 → ∃ r, c ∈ kids r) :
    (∑ c : R, (b c)^2) ≤ ∑ r : R, ∑ c ∈ kids r, (b c)^2 := by
  apply count_charges kids (fun _ c => (b c)^2) (fun c => (b c)^2)
  · intro r c
    exact sq_nonneg _
  · intro c hc
    obtain ⟨r, hr⟩ := incoming c (by intro h; simp [h] at hc)
    exact ⟨r, hr, le_rfl⟩

/-- The recurrence uses instantiated cardinalities coerced to reals:
b = parent port count, s = separator size, a = open-cell port count. -/
theorem finite_square_budget [Fintype R] (kids : R → Finset R)
    (a : R → R → ℝ) (b s : R → ℝ)
    (incoming : ∀ c, b c ≠ 0 → ∃ r, c ∈ kids r)
    (hb : ∀ r, 0 ≤ b r) (hs : ∀ r, 0 ≤ s r)
    (card : ∀ r, (kids r).card ≤ 4)
    (ha : ∀ r, ∀ i ∈ kids r, 0 ≤ a r i)
    (bound : ∀ r, ∀ i ∈ kids r, 3*a r i ≤ 2*b r)
    (total : ∀ r, (∑ i ∈ kids r, a r i) ≤ b r)
    (split : ∀ r, ∀ i ∈ kids r, b i = a r i + s r) :
    (∑ r : R, (b r)^2) ≤ 60*(∑ r : R, (s r)^2) := by
  have hl : ∀ r : R, 6 * (∑ i ∈ kids r, (b i)^2) ≤ 5*(b r)^2+60*(s r)^2 := by
    intro r
    have e : (∑ i ∈ kids r, (b i)^2) = ∑ i ∈ kids r, (a r i+s r)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [split r i hi]
    rw [e]
    exact four_cell_budget _ _ _ _ (hb r) (hs r) (card r) (ha r) (bound r) (total r)
  have hc : (∑ r : R, 6 * (∑ i ∈ kids r, (b i)^2)) ≤
      ∑ r : R, (5*(b r)^2+60*(s r)^2) :=
    Finset.sum_le_sum fun r _ => hl r
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hc
  linarith only [hc, count_boundaries kids b incoming]

/-- The first-moment port bound from a finite rooted hierarchy. -/
theorem height_charge [Fintype R] (kids : R → Finset R)
    (b s h : R → ℝ)
    (hb : ∀ r, 0 ≤ b r) (hh : ∀ r, 0 ≤ h r)
    (incoming : ∀ c, b c ≠ 0 → ∃ r, c ∈ kids r)
    (rise : ∀ r, ∀ c ∈ kids r, h c+1 ≤ h r)
    (split : ∀ r, (∑ c ∈ kids r, b c) ≤ b r+4*s r) :
    (∑ c : R, b c) ≤ 4 * (∑ r : R, h r*s r) := by
  have lhs : (∑ c : R, (h c+1)*b c) ≤ ∑ r : R, ∑ c ∈ kids r, h r*b c := by
    apply count_charges kids (fun r c => h r*b c) (fun c => (h c+1)*b c)
    · intro r c
      exact mul_nonneg (hh r) (hb c)
    · intro c hc
      obtain ⟨r, hr⟩ := incoming c (by intro h0; simp [h0] at hc)
      exact ⟨r, hr, mul_le_mul_of_nonneg_right (rise r c hr) (hb c)⟩
  have rhs : (∑ r : R, ∑ c ∈ kids r, h r*b c) ≤
      ∑ r : R, (h r*b r+4*(h r*s r)) := by
    apply Finset.sum_le_sum
    intro r _
    rw [← Finset.mul_sum]
    have hh' := mul_le_mul_of_nonneg_left (split r) (hh r)
    linarith only [hh']
  have e := lhs.trans rhs
  simp only [add_mul, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at e
  linarith only [e]

theorem link_pair_budget (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  linarith only [sq_nonneg (x-y)]

theorem at_most_four_bridge_budget (x y z w : ℝ) :
    2*(x*y+x*z+x*w+y*z+y*w+z*w) ≤ 3*(x^2+y^2+z^2+w^2) := by
  linarith only [link_pair_budget x y, link_pair_budget x z, link_pair_budget x w,
    link_pair_budget y z, link_pair_budget y w, link_pair_budget z w]

end InheritedPorts
