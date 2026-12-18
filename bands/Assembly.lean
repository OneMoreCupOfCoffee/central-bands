import GlobalBudget
import BoundedFactor
import LowTail
import ProductFlow

/-!
The quantitative comparison now follows from a lower bound on individual
probabilities. It is independent of the number of different factors.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

def capacity (L : ℝ) := 2 + L^3 + 8*L

theorem capacity_ge {L : ℝ} (hl : 1 ≤ L) : 2 ≤ capacity L := by
  have l : 0 ≤ L := by linarith
  unfold capacity
  linarith [pow_nonneg l 3]

namespace Factor
variable {ι : Type} [Fintype ι] (f : ι → Factor)
abbrev Pt := ∀ i, (f i).X
def prob (x : Pt f) := ∏ i, (f i).p (x i)
def value (x : Pt f) := ∑ i, (f i).Y (x i)
def load (x : Pt f) := ∑ i, (f i).D (x i)
def scale := (∑ i, (f i).energy)/8

theorem regular_product (L : ℝ) (hl : 1 ≤ L)
    (hp : ∀ i x, 1 ≤ L * (f i).p x) (hR : 1 ≤ scale f) :
    ∃ G, Regular (prob f) (load f) (value f) G (scale f) (capacity L) := by
  let K := capacity L
  let R := scale f
  have hl0 : 0 ≤ L := by linarith
  have hK := capacity_ge hl
  have bn (i : ι) (x : (f i).X) : (f i).D x ≤ K := by
    exact ((f i).D_le_cube L hl (hp i) x).trans (by unfold K capacity; linarith)
  have osc (i : ι) (x y : (f i).X) (_ : (f i).g x y ≠ 0) :
      |(f i).D x - (f i).D y| ≤ K := by
    have a := (f i).D_nonneg x
    have b := (f i).D_nonneg y
    exact abs_le.mpr (by constructor <;> linarith [bn i x,bn i y])
  have nn (i : ι) (x : (f i).X) := ((f i).pos x).le
  obtain ⟨G,gn,gu,gj,go,ga,gb⟩ :=
    product_flow (X := fun i => (f i).X) (fun i => (f i).p) (fun i => (f i).D)
      (fun i => (f i).Y) (fun i => (f i).g) K nn (fun i => (f i).nn) (fun i => (f i).up)
      (fun i => (f i).jump) osc (fun i => (f i).hin) (fun i => (f i).hout)
  have mean : (∑ i, ∑ x, (f i).p x * (f i).D x) = 8*R := by
    simp only [Factor.mean,R,scale]
    ring
  refine ⟨G,hR,hK,fun x => prod_pos (fun i _ => (f i).pos (x i)),?_,?_,gn,gu,gj,go,ga,gb,?_,?_⟩
  · exact prod_mass (X := fun i => (f i).X) (fun i => (f i).p) fun i => (f i).mass
  · exact product_rise (X := fun i => (f i).X) (fun i => (f i).Y) (fun i => (f i).rise)
  · intro x
    have hs := sum_le_sum (s := univ) fun i _ =>
      (f i).D_le_energy L hl (hp i) (x i)
    rw [← mul_sum,← mul_sum] at hs
    have le : 8*L ≤ capacity L := by unfold capacity; linarith [pow_nonneg hl0 3]
    apply le_trans _ (mul_le_mul_of_nonneg_right le (show 0 ≤ scale f by linarith))
    unfold load scale
    linarith only [hs]
  exact low_tail (X := fun i => (f i).X) (fun i => (f i).p) (fun i => (f i).D)
    K R nn (fun i => (f i).mass) hK (fun i => (f i).D_nonneg) bn hR mean

def active := univ.filter (fun i => ∃ x y : (f i).X, x < y)

theorem active_bound (L : ℝ) (hl : 1 ≤ L) (hp : ∀ i x, 1 ≤ L * (f i).p x) :
    ((active f).card : ℝ) ≤ 16*L * scale f := by
  have each : ∀ i ∈ active f, (1:ℝ) ≤ 2*L*(f i).energy := by
    intro i hi
    exact (f i).energy_lower L hl (hp i) (mem_filter.mp hi).2
  calc
    _ = ∑ _i ∈ active f, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ active f, 2*L*(f i).energy := sum_le_sum each
    _ ≤ ∑ i, 2*L*(f i).energy := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (by linarith) (f i).energy_nonneg)
    _ = _ := by rw [← mul_sum]; unfold scale; ring

#print axioms regular_product
#print axioms active_bound
end Factor
#print axioms capacity_ge
end
end Bands
