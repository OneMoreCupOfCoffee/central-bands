import Families
import Multiplier

/-!
The comparison for h-families applied to the actual horizontal and
vertical flows. The auxiliary chain has m+1 positions.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [PartialOrder V]
variable (m : ℕ) (p d : V → ℝ) (g : V → V → ℝ) (Y : V → ℝ)

def horiz (x y : V × Fin (m+1)) : ℝ :=
  if y.2 = x.2 then g x.1 y.1 * r m (d x.1) x.2.val else 0

def vert (x y : V × Fin (m+1)) : ℝ :=
  if y.1 = x.1 ∧ y.2.val = x.2.val+1
  then p x.1 * vertical m (d x.1) (x.2.val+1) else 0

def lifted (x y : V × Fin (m+1)) : ℝ :=
  horiz m d g x y + vert m p d x y

def total (x : V × Fin (m+1)) : ℝ := Y x.1 + c m x.2.val

omit [PartialOrder V] in
theorem lifted_nn (hp : ∀ x, 0 ≤ p x) (hg : ∀ x y, 0 ≤ g x y)
    (hd : ∀ x, (m:ℝ) < 4*d x) (x y : V × Fin (m+1)) :
    0 ≤ lifted m p d g x y := by
  apply add_nonneg
  · unfold horiz
    split
    · exact mul_nonneg (hg _ _) (r_pos (hd _) _).le
    · exact le_rfl
  unfold vert
  split
  · exact mul_nonneg (hp _) (vertical_bounds (hd _) (show x.2.val+1 ≤ m+1 by omega)).1
  · exact le_rfl

theorem lifted_step
    (up : ∀ x y, g x y ≠ 0 → x < y)
    (jump : ∀ x y, g x y ≠ 0 → Y y = Y x + 1)
    (x y : V × Fin (m+1)) (e : lifted m p d g x y ≠ 0) :
    x < y ∧ total m Y y = total m Y x + 1 := by
  by_cases h : horiz m d g x y = 0
  · rw [lifted,h,zero_add] at e
    unfold vert at e
    split at e
    · rename_i v
      have lt : x.2 < y.2 := Fin.lt_def.mpr (by omega)
      refine ⟨lt_of_le_not_ge ⟨v.1.ge,lt.le⟩ (fun le => lt.not_ge le.2),?_⟩
      unfold total c
      rw [v.1,v.2,Nat.cast_add,Nat.cast_one]
      ring
    exact (e rfl).elim
  unfold horiz at h
  split at h
  · rename_i v
    have lt := up _ _ (left_ne_zero_of_mul h)
    refine ⟨lt_of_le_not_ge ⟨lt.le,v.ge⟩ (fun le => lt.not_ge le.1),?_⟩
    unfold total
    rw [jump _ _ (left_ne_zero_of_mul h),v]
    ring
  exact (h rfl).elim

variable [Fintype V]

theorem lifted_family (s : Finset V) (hs : family s (m+1))
    (hp : ∀ x, 0 ≤ p x) (hg : ∀ x y, 0 ≤ g x y) (hd : ∀ x, (m:ℝ) < 4*d x)
    (up : ∀ x y, g x y ≠ 0 → x < y)
    (jump : ∀ x y, g x y ≠ 0 → Y y = Y x + 1) :
    let f := lifted m p d g
    let z := total m Y
    ∑ x ∈ s, p x ≤
      (∑ x, step (middle z x) * outgoing f x) + (∑ x, defect f z x) +
      ∑ x, max (p x.1 - max (incoming f x) (outgoing f x)) 0 := by
  have le := lifted_step m p d g Y up jump
  exact family_bound s hs p _ _ (lifted_nn m p d g hp hg hd)
    (fun x y e => (le x y e).1) (fun x y e => (le x y e).2)

#print axioms lifted_nn
#print axioms lifted_step
#print axioms lifted_family
end
end Bands
