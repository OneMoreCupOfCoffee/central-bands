import Crossing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite probabilistic factors equipped with a tight upward flow.
The local size bound uses positive point masses instead of dividing
by the energy, so it includes antichain factors of zero energy.
-/
namespace Bands
open Finset
open scoped Classical
noncomputable section

structure Factor where
  X : Type
  ord : PartialOrder X
  fin : Fintype X
  p : X → ℝ
  D : X → ℝ
  Y : X → ℝ
  g : X → X → ℝ
  pos : ∀ x, 0 < p x
  mass : (∑ x, p x) = 1
  rise : ∀ x y, x < y → Y x + 1 ≤ Y y
  nn : ∀ x y, 0 ≤ g x y
  up : ∀ x y, g x y ≠ 0 → x < y
  jump : ∀ x y, g x y ≠ 0 → Y y = Y x + 1
  hin : ∀ x, incoming g x = p x * (D x + Y x/2)
  hout : ∀ x, outgoing g x = p x * (D x - Y x/2)

attribute [instance] Factor.ord Factor.fin

namespace Factor

variable (q : Factor)

def energy := ∑ x, q.p x * (q.Y x)^2

theorem D_nonneg (x : q.X) : 0 ≤ q.D x := by
  have ina : 0 ≤ incoming q.g x := sum_nonneg fun i _ => q.nn i x
  have outa : 0 ≤ outgoing q.g x := sum_nonneg fun i _ => q.nn x i
  rw [q.hin] at ina
  rw [q.hout] at outa
  linarith [nonneg_of_mul_nonneg_right ina (q.pos x),
    nonneg_of_mul_nonneg_right outa (q.pos x)]

theorem mean : (∑ x, q.p x * q.D x) = q.energy := by
  have var : ∑ x, q.Y x * (incoming q.g x - outgoing q.g x) =
      ∑ x, outgoing q.g x := by
    rw [gain q.g q.Y]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases h : q.g x y = 0
    · simp [h]
    rw [q.jump x y h]
    ring
  have eq : (∑ x, incoming q.g x) = ∑ x, outgoing q.g x := by
    unfold incoming outgoing
    exact sum_comm
  calc
    _ = ∑ x, (incoming q.g x + outgoing q.g x) / 2 := by
      apply sum_congr rfl
      intro x _
      rw [q.hin,q.hout]
      ring
    _ = ∑ x, q.Y x * (incoming q.g x - outgoing q.g x) := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,eq,var]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [q.hin,q.hout]
      ring

theorem energy_nonneg : 0 ≤ q.energy :=
  sum_nonneg fun x _ => mul_nonneg (q.pos x).le (sq_nonneg _)

theorem energy_pos (h : ∃ x y : q.X, x < y) : 0 < q.energy := by
  by_contra hn
  have z (x : q.X) : q.Y x = 0 := by
    by_contra ne
    apply hn
    exact lt_of_lt_of_le (mul_pos (q.pos x) (sq_pos_of_ne_zero ne))
      (single_le_sum (f := fun v => q.p v * (q.Y v)^2)
        (fun v _ => mul_nonneg (q.pos v).le (sq_nonneg _)) (mem_univ x))
  obtain ⟨x,y,hxy⟩ := h
  linarith [z x,z y,q.rise x y hxy]

theorem exists_K :
    ∃ K : ℝ, 2 ≤ K ∧ (∀ x, q.D x ≤ K) ∧ (∀ x, 8 * q.D x ≤ K * q.energy) := by
  let b (x : q.X) := q.D x + 8 / q.p x
  have rate (x : q.X) : 0 ≤ 8 / q.p x := div_nonneg (by norm_num) (q.pos x).le
  have nn (x : q.X) : 0 ≤ b x := add_nonneg (q.D_nonneg x) (rate x)
  let K := 2 + ∑ x, b x
  have hK : 2 ≤ K := le_add_of_nonneg_right (sum_nonneg fun x _ => nn x)
  have lim (x : q.X) : b x ≤ K :=
    (single_le_sum (f := b) (fun v _ => nn v) (mem_univ x)).trans
      (le_add_of_nonneg_left (by norm_num))
  refine ⟨K,hK,fun x => (le_add_of_nonneg_right (rate x)).trans (lim x),?_⟩
  intro x
  have term : q.p x * q.D x ≤ q.energy := by
    rw [← q.mean]
    exact single_le_sum (f := fun v => q.p v * q.D v)
      (fun v _ => mul_nonneg (q.pos v).le (q.D_nonneg v)) (mem_univ x)
  calc
    _ = 8 / q.p x * (q.p x * q.D x) := by
      have hx := q.pos x
      field_simp
    _ ≤ 8 / q.p x * q.energy := mul_le_mul_of_nonneg_left term (rate x)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (q.D_nonneg x)).trans (lim x)) q.energy_nonneg

section
variable {V : Type} [Fintype V] (p Y : V → ℝ) (g : V → V → ℝ)

theorem exists_D (pos : ∀ x, 0 < p x)
    (divergence : ∀ x, incoming g x - outgoing g x = p x * Y x) :
    ∃ D : V → ℝ, (∀ x, incoming g x = p x * (D x + Y x/2)) ∧
      (∀ x, outgoing g x = p x * (D x - Y x/2)) := by
  refine ⟨fun x => (incoming g x + outgoing g x) / (2*p x), ?_, ?_⟩
  all_goals
    intro x
    have hx := pos x
    field_simp
    linarith [divergence x]

def ofFlow [PartialOrder V] (pos : ∀ x, 0 < p x) (mass : (∑ x, p x) = 1)
    (rise : ∀ x y, x < y → Y x + 1 ≤ Y y)
    (nn : ∀ x y, 0 ≤ g x y) (up : ∀ x y, g x y ≠ 0 → x < y)
    (jump : ∀ x y, g x y ≠ 0 → Y y = Y x + 1)
    (divergence : ∀ x, incoming g x - outgoing g x = p x * Y x) : Factor where
  X := V
  ord := inferInstance
  fin := inferInstance
  p := p
  D := (exists_D p Y g pos divergence).choose
  Y := Y
  g := g
  pos := pos
  mass := mass
  rise := rise
  nn := nn
  up := up
  jump := jump
  hin := (exists_D p Y g pos divergence).choose_spec.1
  hout := (exists_D p Y g pos divergence).choose_spec.2
end

#print axioms D_nonneg
#print axioms mean
#print axioms energy_nonneg
#print axioms energy_pos
#print axioms exists_K
#print axioms exists_D
#print axioms ofFlow
end Factor
end
end Bands
