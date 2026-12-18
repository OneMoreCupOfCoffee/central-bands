import Crossing
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
On a product a move changes one coordinate. Its flow is the local flow
multiplied by the masses of every unchanged coordinate. No common state
space or lower bound on the frequencies of factor types is needed.
-/
namespace Bands
open Finset Function
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {X : ι → Type}

private theorem sum_off (F : ∀ i, X i → ℝ) (x y : ∀ i, X i) (i : ι)
    (e : ∀ j, j ≠ i → x j = y j) :
    (∑ j, F j (x j)) - (∑ j, F j (y j)) = F i (x i) - F i (y i) := by
  rw [← sum_sub_distrib,sum_eq_single i]
  · intro j _ ne
    rw [e j ne,sub_self]
  · simp

theorem product_rise [∀ i, PartialOrder (X i)] (Y : ∀ i, X i → ℝ)
    (rise : ∀ i x y, x < y → Y i x + 1 ≤ Y i y)
    (x y : ∀ i, X i) (lt : x < y) :
    (∑ i, Y i (x i)) + 1 ≤ ∑ i, Y i (y i) := by
  obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by
    by_contra! all
    exact lt.ne (funext all)
  have monot (j : ι) : 0 ≤ Y j (y j) - Y j (x j) := by
    by_cases e : x j = y j
    · rw [e,sub_self]
    linarith only [rise _ _ _ (lt_of_le_of_ne (lt.le j) e)]
  have h := single_le_sum (f := fun j => Y j (y j) - Y j (x j))
    (fun j _ => monot j) (mem_univ i)
  rw [sum_sub_distrib] at h
  linarith only [h,rise _ _ _ (lt_of_le_of_ne (lt.le i) ne)]

variable [DecidableEq ι] [∀ i, Fintype (X i)]

private theorem sum_line (x : ∀ i, X i) (i : ι) (F : (∀ i, X i) → ℝ) :
    (∑ y : ∀ i, X i, if ∀ j, j ≠ i → x j = y j then F y else 0) =
      ∑ a : X i, F (update x i a) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => update x i a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,fun j ne => (update_of_ne ne _ _).symm⟩
  · intro a _ b _ eq
    simpa only [update_self] using congrFun eq i
  intro y hy
  refine ⟨y i,mem_univ _,?_⟩
  funext j
  by_cases e : j = i
  · subst j
    exact update_self _ _ _
  rw [update_of_ne e]
  exact (mem_filter.mp hy).2 j e

private def oneAxis (p : ∀ i, X i → ℝ) (g : ∀ i, X i → X i → ℝ) (i : ι)
    (x y : ∀ i, X i) : ℝ :=
  if ∀ j, j ≠ i → x j = y j
  then (∏ j ∈ univ.erase i, p j (x j)) * g i (x i) (y i) else 0

private theorem axis_out (p : ∀ i, X i → ℝ) (g : ∀ i, X i → X i → ℝ) (i : ι)
    (x : ∀ i, X i) :
    (∑ y, oneAxis p g i x y) =
      (∏ j ∈ univ.erase i, p j (x j)) * outgoing (g i) (x i) := by
  unfold oneAxis outgoing
  rw [sum_line x i (fun y => (∏ j ∈ univ.erase i, p j (x j)) * g i (x i) (y i)),mul_sum]
  simp only [update_self]

private theorem axis_in (p : ∀ i, X i → ℝ) (g : ∀ i, X i → X i → ℝ) (i : ι)
    (x : ∀ i, X i) :
    (∑ y, oneAxis p g i y x) =
      (∏ j ∈ univ.erase i, p j (x j)) * incoming (g i) (x i) := by
  have rev (y : ∀ i, X i) : oneAxis p g i y x =
      if ∀ j, j ≠ i → x j = y j
      then (∏ j ∈ univ.erase i, p j (x j)) * g i (y i) (x i) else 0 := by
    unfold oneAxis
    by_cases h : ∀ j, j ≠ i → x j = y j
    · rw [ite_eq_left h,ite_eq_left (show ∀ j, j ≠ i → y j = x j from fun j ne => (h j ne).symm)]
      congr 1
      exact prod_congr rfl (fun j hj => by rw [h j (mem_erase.mp hj).1])
    have nh : ¬ ∀ j, j ≠ i → y j = x j := fun e => h (fun j ne => (e j ne).symm)
    rw [ite_eq_right h,ite_eq_right nh]
  simp only [rev,incoming]
  rw [sum_line x i (fun y => (∏ j ∈ univ.erase i, p j (x j)) * g i (y i) (x i)),mul_sum]
  simp only [update_self]

variable [∀ i, PartialOrder (X i)]

theorem product_flow (p D Y : ∀ i, X i → ℝ) (g : ∀ i, X i → X i → ℝ) (K : ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hg : ∀ i x y, 0 ≤ g i x y)
    (up : ∀ i x y, g i x y ≠ 0 → x < y)
    (jump : ∀ i x y, g i x y ≠ 0 → Y i y = Y i x + 1)
    (osc : ∀ i x y, g i x y ≠ 0 → |D i x - D i y| ≤ K)
    (hin : ∀ i x, incoming (g i) x = p i x * (D i x + Y i x/2))
    (hout : ∀ i x, outgoing (g i) x = p i x * (D i x - Y i x/2)) :
    ∃ G : (∀ i, X i) → (∀ i, X i) → ℝ,
      (∀ x y, 0 ≤ G x y) ∧
      (∀ x y, G x y ≠ 0 → x < y) ∧
      (∀ x y, G x y ≠ 0 → (∑ i, Y i (y i)) = (∑ i, Y i (x i)) + 1) ∧
      (∀ x y, G x y ≠ 0 → |(∑ i, D i (x i)) - (∑ i, D i (y i))| ≤ K) ∧
      (∀ x, incoming G x = (∏ i, p i (x i)) * ((∑ i, D i (x i)) + (∑ i, Y i (x i))/2)) ∧
      (∀ x, outgoing G x = (∏ i, p i (x i)) * ((∑ i, D i (x i)) - (∑ i, Y i (x i))/2)) := by
  let G := fun x y => ∑ i, oneAxis p g i x y
  have edge (x y : ∀ i, X i) (ne : G x y ≠ 0) :
      ∃ i, (∀ j, j ≠ i → x j = y j) ∧ g i (x i) (y i) ≠ 0 := by
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ne
    unfold oneAxis at hi
    split at hi
    · exact ⟨i,by assumption,right_ne_zero_of_mul hi⟩
    exact (hi rfl).elim
  refine ⟨G,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    apply sum_nonneg
    intro i _
    unfold oneAxis
    split
    · exact mul_nonneg (prod_nonneg (fun j _ => hp j _)) (hg _ _ _)
    exact le_rfl
  · intro x y ne
    obtain ⟨i,off,e⟩ := edge x y ne
    have lt := up i _ _ e
    refine lt_of_le_not_ge ?_ (fun le => lt.not_ge (le i))
    intro j
    by_cases eq : j = i
    · subst j
      exact lt.le
    exact (off j eq).le
  · intro x y ne
    obtain ⟨i,off,e⟩ := edge x y ne
    linarith only [sum_off Y x y i off,jump i _ _ e]
  · intro x y ne
    obtain ⟨i,off,e⟩ := edge x y ne
    rw [sum_off D x y i off]
    exact osc _ _ _ e
  · intro x
    unfold incoming G
    rw [sum_comm]
    simp only [axis_in,hin,← mul_assoc,prod_erase_mul _ _ (mem_univ _),
      ← mul_sum,sum_add_distrib,div_eq_mul_inv,← sum_mul]
  intro x
  unfold outgoing G
  rw [sum_comm]
  simp only [axis_out,hout,← mul_assoc,prod_erase_mul _ _ (mem_univ _),
    ← mul_sum,sum_sub_distrib,div_eq_mul_inv,← sum_mul]

#print axioms product_rise
#print axioms product_flow
end
end Bands
