import LiftedFlow
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The middle band in the auxiliary product projects to one half-open
window. Each original point in the window occurs exactly once.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

def window (u : ℝ) (h : ℕ) (y : ℝ) : Prop :=
  u - (h:ℝ)/2 ≤ y ∧ y < u + (h:ℝ)/2

theorem window_iff (m : ℕ) (u : ℝ) (Y : V → ℝ) (x : V) :
    window u (m+1) (Y x) ↔ ∃ i, middle (fun v => total m Y v - u) (x,i) := by
  simp only [window,middle,total,c,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨lo,hi⟩
    let t := Y x - u + ((m:ℝ)+1)/2
    have nn : 0 ≤ t := by unfold t; linarith
    have bound : ⌊t⌋₊ < m+1 := (Nat.floor_lt nn).mpr (by
      rw [Nat.cast_add,Nat.cast_one]
      unfold t
      linarith)
    refine ⟨⟨m-⌊t⌋₊,by omega⟩,?_⟩
    simp only [Nat.cast_sub (Nat.le_of_lt_succ bound)]
    have hl := Nat.floor_le nn
    have hu := Nat.lt_floor_add_one t
    unfold t at *
    constructor <;> linarith
  · rintro ⟨i,lo,hi⟩
    have il : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
    have iu : (i.val:ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    constructor <;> linarith

theorem middle_unique (m : ℕ) (u : ℝ) (Y : V → ℝ) (x : V) (i j : Fin (m+1))
    (hi : middle (fun v => total m Y v - u) (x,i))
    (hj : middle (fun v => total m Y v - u) (x,j)) : i = j := by
  simp only [middle,total,c] at hi hj
  rcases lt_trichotomy i j with lt|eq|gt
  · have gap : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (Fin.lt_def.mp lt)
    linarith
  · exact eq
  have gap : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (Fin.lt_def.mp gt)
  linarith

variable [Fintype V]

theorem tiling (m : ℕ) (u : ℝ) (Y p : V → ℝ) :
    (∑ x : V × Fin (m+1), step (middle (fun v => total m Y v - u) x) * p x.1) =
    ∑ x : V, step (window u (m+1) (Y x)) * p x := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases h : window u (m+1) (Y x)
  · obtain ⟨i,hi⟩ := (window_iff m u Y x).mp h
    rw [sum_eq_single i]
    · simp only [step,hi,h,ite_true]
    · intro j _ ne
      have hj : ¬ middle (fun v => total m Y v - u) (x,j) :=
        fun e => ne (middle_unique m u Y x j i e hi)
      simp only [step,hj,ite_false,zero_mul]
    · simp
  have none (j : Fin (m+1)) : ¬ middle (fun v => total m Y v - u) (x,j) :=
    fun e => h ((window_iff m u Y x).mpr ⟨j,e⟩)
  simp only [step,h,none,ite_false,zero_mul,sum_const_zero]

variable [PartialOrder V]

theorem window_family (m : ℕ) (u : ℝ) (Y : V → ℝ)
    (rise : ∀ x y, x < y → Y x + 1 ≤ Y y) :
    family ((univ : Finset V).filter (fun x => window u (m+1) (Y x))) (m+1) := by
  have choices (x : V) : ∃ i : Fin (m+1),
      window u (m+1) (Y x) → middle (fun v => total m Y v - u) (x,i) := by
    by_cases h : window u (m+1) (Y x)
    · obtain ⟨i,e⟩ := (window_iff m u Y x).mp h
      exact ⟨i,fun _ => e⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose k hk using choices
  refine (lift_iff _).mpr ⟨k,?_⟩
  intro x hx y hy xy
  have lo := (hk x (mem_filter.mp hx).2).1
  have hi := (hk y (mem_filter.mp hy).2).2
  simp only [total,c] at lo hi
  have lt : ((k y).val:ℝ) < (k x).val := by linarith only [lo,hi,rise x y xy]
  exact Fin.lt_def.mpr (by exact_mod_cast lt)

#print axioms window_iff
#print axioms middle_unique
#print axioms tiling
#print axioms window_family
end
end Bands
