import Families
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-!
Selecting h values of any strictly increasing map gives an h-family.
For finite chains, a centered rank is the weighted least-square score.
The proof uses positive association of two increasing functions of
one ordered variable, allowing arbitrary positive probability masses.
-/
namespace Bands
open Finset
open scoped Classical

theorem value_family {V : Type} [PartialOrder V] [Fintype V]
    {U : Type*} [LinearOrder U] (F : V → U) (hF : StrictMono F) (t : Finset U) :
    family (univ.filter fun x => F x ∈ t) t.card := by
  intro s sub total
  have inj : Set.InjOn F (s : Set V) := by
    intro x hx y hy eq
    by_contra ne
    rcases total x hx y hy with le|le
    · exact (hF (lt_of_le_of_ne le ne)).ne eq
    exact (hF (lt_of_le_of_ne le (Ne.symm ne))).ne eq.symm
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (sub hx)).2

theorem ordered_pairing {V : Type} [LinearOrder V] [Fintype V]
    (p Z H : V → ℝ) (hp : ∀ x, 0 < p x) (mass : (∑ x, p x) = 1)
    (center : (∑ x, p x * Z x) = 0) (mz : Monotone Z) (mh : Monotone H) :
    0 ≤ ∑ x, p x * Z x * H x := by
  have pos : 0 ≤ ∑ i, ∑ j, p i * p j * ((Z i - Z j) * (H i - H j)) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i).le (hp j).le) ?_
    rcases le_total i j with le|le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mz le)) (sub_nonpos.mpr (mh le))
    exact mul_nonneg (sub_nonneg.mpr (mz le)) (sub_nonneg.mpr (mh le))
  have eq (i j : V) : p i * p j * ((Z i - Z j) * (H i - H j)) =
      (p i*Z i*H i) * p j + p i * (p j*Z j*H j) -
      (p i*Z i) * (p j*H j) - (p i*H i) * (p j*Z j) := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    mass,center,mul_zero,zero_mul,mul_one,one_mul,sub_zero] at pos
  linarith only [pos]

theorem ordered_residual {k : ℕ} (Y : Fin k → ℝ) (a : ℝ)
    (rise : ∀ i j, i < j → Y i + 1 ≤ Y j) :
    Monotone (fun i => Y i - ((i.val : ℝ) - a)) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have le := rise i.castSucc i.succ Fin.castSucc_lt_succ
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    linarith only [le]

theorem ordered_score {k : ℕ} (p Y : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (mass : (∑ i, p i) = 1) (rise : ∀ i j, i < j → Y i + 1 ≤ Y j)
    (opt : ∀ Z : Fin k → ℝ, (∀ i j, i < j → Z i + 1 ≤ Z j) →
      (∑ i, p i * Y i ^ 2) ≤ ∑ i, p i * Z i ^ 2) (i : Fin k) :
    Y i = (i.val : ℝ) - ∑ j, p j * (j.val : ℝ) := by
  let a := ∑ j, p j * (j.val : ℝ)
  let Z := fun j : Fin k => (j.val : ℝ) - a
  let H := fun j => Y j - Z j
  have center : (∑ j, p j * Z j) = 0 := by
    simp only [Z,mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul,a,sub_self]
  have inc (x y : Fin k) (lt : x < y) : Z x + 1 ≤ Z y := by
    have le : (x.val : ℝ) + 1 ≤ (y.val : ℝ) := by
      exact_mod_cast (show x.val + 1 ≤ y.val from lt)
    unfold Z
    linarith only [le]
  have mz : Monotone Z := fun x y le => sub_le_sub (Nat.cast_le.mpr (Fin.le_def.mp le)) le_rfl
  have good := ordered_pairing p Z H hp mass center mz (ordered_residual Y a rise)
  have eq : (∑ j, p j * Y j ^ 2) = (∑ j, p j * Z j ^ 2) +
      2 * (∑ j, p j * Z j * H j) + (∑ j, p j * H j ^ 2) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold H; ring
  have term := single_le_sum (f:=fun j => p j * H j ^ 2)
    (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (mem_univ i)
  change Y i = Z i
  by_contra ne
  have strict : 0 < p i * H i ^ 2 := mul_pos (hp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  linarith only [eq,term,strict,good,opt Z inc]

#print axioms value_family
#print axioms ordered_pairing
#print axioms ordered_residual
#print axioms ordered_score
end Bands
