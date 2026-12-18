import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
An antichain can consume at most the mass crossing one cut, plus
the cost of defects in coverage and the cost of divergence with
the wrong sign. The weights need not define a normalized flow.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V]
variable (f : V → V → ℝ) (s : Finset V) (z : V → ℝ)

def incoming (x : V) := ∑ y, f y x
def outgoing (x : V) := ∑ y, f x y

def above (x : V) := ∃ a ∈ s, a < x

def step (p : Prop) : ℝ := if p then 1 else 0

theorem step_nonneg (p : Prop) : 0 ≤ step p := by unfold step; split <;> norm_num

omit [PartialOrder V] in
theorem gain (k : V → ℝ) :
    ∑ x, k x * (incoming f x - outgoing f x) =
    ∑ x, ∑ y, (k y - k x) * f x y := by
  simp only [incoming, outgoing, mul_sub, sub_mul, mul_sum, sum_sub_distrib]
  rw [sum_comm (f := fun x y => k x * f y x)]

omit [Fintype V] in
theorem edge_charge (ind : ∀ a ∈ s, ∀ b ∈ s, ¬ a < b) {x y : V} (lt : x < y) :
    step (x ∈ s) ≤ step (above s y) - step (above s x) := by
  by_cases a : above s x
  · obtain ⟨u,us,ux⟩ := a
    have ax : above s x := ⟨u,us,ux⟩
    have ay : above s y := ⟨u,us,lt_trans ux lt⟩
    have out : x ∉ s := fun xs => ind u us x xs ux
    simp [step,ax,ay,out]
  by_cases xs : x ∈ s
  · have ay : above s y := ⟨x,xs,lt⟩
    simp [step,a,ay,xs]
  simp only [step,ite_eq_right a,ite_eq_right xs,sub_zero]
  split <;> norm_num

theorem antichain_cost (ind : ∀ a ∈ s, ∀ b ∈ s, ¬ a < b)
    (nn : ∀ x y, 0 ≤ f x y) (up : ∀ x y, f x y ≠ 0 → x < y) :
    ∑ x ∈ s, max (incoming f x) (outgoing f x) ≤
      ∑ x, max (incoming f x - outgoing f x) 0 := by
  have pay : ∑ x, step (x ∈ s) * outgoing f x ≤
      ∑ x, step (above s x) * (incoming f x - outgoing f x) := by
    rw [gain f (fun x => step (above s x))]
    apply sum_le_sum
    intro x _
    unfold outgoing
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    by_cases zero : f x y = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_right (edge_charge s ind (up x y zero)) (nn x y)
  have eq : (∑ x ∈ s, max (incoming f x) (outgoing f x)) =
      ∑ x, step (x ∈ s) * max (incoming f x) (outgoing f x) := by
    simp [step,ite_mul]
  rw [eq]
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr pay)
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases xs : x ∈ s
  · have a : ¬ above s x := by
      rintro ⟨u,us,ux⟩
      exact ind u us x xs ux
    simp only [step,ite_eq_left xs,ite_eq_right a,one_mul,zero_mul,sub_zero]
    rcases le_total (incoming f x) (outgoing f x) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      linarith
  simp only [step,ite_eq_right xs,zero_mul]
  split
  · rw [one_mul]
    exact sub_le_sub_left (le_max_left _ _) _
  · rw [zero_mul]
    exact sub_le_sub_left (le_max_right _ _) _

def defect (x : V) : ℝ :=
  if z x < 1/2 then max (incoming f x - outgoing f x) 0
  else max (outgoing f x - incoming f x) 0

def middle (x : V) : Prop := -(1:ℝ)/2 ≤ z x ∧ z x < 1/2

omit [PartialOrder V] in
theorem across (jump : ∀ x y, f x y ≠ 0 → z y = z x + 1) :
    ∑ x, step (1/2 ≤ z x) * (incoming f x - outgoing f x) =
    ∑ x, step (middle z x) * outgoing f x := by
  rw [gain f (fun x => step (1/2 ≤ z x))]
  apply sum_congr rfl
  intro x _
  unfold outgoing
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases zero : f x y = 0
  · simp [zero]
  have e := jump x y zero
  unfold step middle
  congr 1
  by_cases low : z x < 1/2
  · by_cases h : -(1:ℝ)/2 ≤ z x
    · rw [ite_eq_left (show 1/2 ≤ z y by linarith),ite_eq_right (not_le.mpr low),
        ite_eq_left (And.intro h low),sub_zero]
    · rw [ite_eq_right (show ¬ 1/2 ≤ z y by linarith),ite_eq_right (not_le.mpr low),
        ite_eq_right (fun p => h p.1),sub_zero]
  · rw [ite_eq_left (show 1/2 ≤ z y by linarith),ite_eq_left (le_of_not_gt low),
      ite_eq_right (fun p => low p.2),sub_self]

omit [PartialOrder V] in
theorem crossing_cost (jump : ∀ x y, f x y ≠ 0 → z y = z x + 1) :
    ∑ x, max (incoming f x - outgoing f x) 0 =
      (∑ x, step (middle z x) * outgoing f x) + ∑ x, defect f z x := by
  rw [← across f z jump, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold defect step
  by_cases low : z x < 1/2
  · rw [ite_eq_right (not_le.mpr low),ite_eq_left low,zero_mul,zero_add]
  simp only [ite_eq_right low, ite_eq_left (le_of_not_gt low),one_mul]
  rcases le_total (incoming f x) (outgoing f x) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]

theorem comparison (ind : ∀ a ∈ s, ∀ b ∈ s, ¬ a < b)
    (nn : ∀ x y, 0 ≤ f x y) (up : ∀ x y, f x y ≠ 0 → x < y)
    (jump : ∀ x y, f x y ≠ 0 → z y = z x + 1)
    (p : V → ℝ) :
    ∑ x ∈ s, p x ≤
      (∑ x, step (middle z x) * outgoing f x) + (∑ x, defect f z x) +
      ∑ x, max (p x - max (incoming f x) (outgoing f x)) 0 := by
  rw [← crossing_cost f z jump]
  have eq : (∑ x ∈ s, p x) = (∑ x ∈ s, max (incoming f x) (outgoing f x)) +
      ∑ x ∈ s, (p x - max (incoming f x) (outgoing f x)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    linarith
  rw [eq]
  apply add_le_add (antichain_cost f s ind nn up)
  exact le_trans (sum_le_sum (fun _ _ => le_max_left _ 0))
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => le_max_right _ _))

#print axioms gain
#print axioms edge_charge
#print axioms antichain_cost
#print axioms across
#print axioms crossing_cost
#print axioms comparison
end
end Bands
