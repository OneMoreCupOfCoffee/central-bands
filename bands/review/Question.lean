import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A stand-alone statement. No imports from the proposed solution.
The constant precedes the number of factors, their distributions
and the height. The local scores are chosen before the height.
-/
namespace Review
open Finset
open scoped Classical
noncomputable section

def allowed {V : Type} [PartialOrder V] (s : Finset V) (h : ℕ) : Prop :=
  ∀ t : Finset V, (∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x) → (t ∩ s).card ≤ h

def minimum {V : Type} [PartialOrder V] [Fintype V] (p Y : V → ℝ) : Prop :=
  (∀ x y, x < y → Y x + 1 ≤ Y y) ∧ (∑ x, p x * Y x = 0) ∧
  ∀ Z : V → ℝ, (∀ x y, x < y → Z x + 1 ≤ Z y) →
    (∑ x, p x * Y x ^ 2) ≤ ∑ x, p x * (Z x - ∑ t, p t * Z t)^2

def question : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, C ≤ (n:ℝ) →
    ∀ (X : Fin n → Type) [∀ i, PartialOrder (X i)] [∀ i, Fintype (X i)],
    (∀ i, ∃ x y : X i, x < y) →
    ∀ p : ∀ i, X i → ℝ, (∀ i, ∑ x, p i x = 1) → (∀ i x, 1/L ≤ p i x) →
    ∃ Y : ∀ i, X i → ℝ, (∀ i, minimum (p i) (Y i)) ∧
    ∀ h : ℕ, 0 < h →
      let b := univ.filter (fun x : ∀ i, X i =>
        -(h:ℝ)/2 ≤ ∑ i, Y i (x i) ∧ (∑ i, Y i (x i)) < (h:ℝ)/2)
      allowed b h ∧
      ∀ s : Finset (∀ i, X i), allowed s h →
        (∑ x ∈ s, ∏ i, p i (x i)) ≤ (1+C/(n:ℝ)) * (∑ x ∈ b, ∏ i, p i (x i))

end
end Review
