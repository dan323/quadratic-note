module

public import Mathlib

/-!
# Quadratic Lie algebras and their central series

For a quadratic Lie algebra, `(C^{k+1})^⊥ = Z_k`. This gives the inequality
`dim n ≤ dim n/C^m + dim n/C^{m+1}` when `C^{2m} = 0` (`finrank_le_quotients`).
-/

open LieModule Module

@[expose] public noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

section Quadratic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- `B` is a quadratic structure: symmetric, invariant and nondegenerate. -/
structure IsQuadratic (B : L →ₗ[K] L →ₗ[K] K) : Prop where
  symm : ∀ x y, B x y = B y x
  invariant : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆
  nondegenerate : ∀ x, (∀ y, B x y = 0) → x = 0

/-- `y ∈ Z_{k+1}` exactly when every bracket with `y` lies in `Z_k`. -/
lemma mem_ucs_succ {k : ℕ} {y : L} :
    y ∈ (⊥ : LieSubmodule K L L).ucs (k + 1) ↔ ∀ z : L, ⁅z, y⁆ ∈ (⊥ : LieSubmodule K L L).ucs k := by
  rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]

/-- If `C^{a+b+1} = 0` then `C^{a+1} ⊆ Z_b`. -/
lemma lcs_le_ucs (a b : ℕ) (h : lowerCentralSeries K L L (a + b) = ⊥) :
    lowerCentralSeries K L L a ≤ (⊥ : LieSubmodule K L L).ucs b := by
  induction b generalizing a with
  | zero => simpa using h.le
  | succ b ih =>
    intro y hy
    rw [mem_ucs_succ]
    intro x
    refine ih (a + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc]) ?_
    rw [lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

/-- `(C^{k+1})^⊥ ⊆ Z_k`. -/
lemma mem_ucs_of_orthogonal {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B) (k : ℕ) (y : L)
    (hy : ∀ z ∈ lowerCentralSeries K L L k, B z y = 0) : y ∈ (⊥ : LieSubmodule K L L).ucs k := by
  induction k generalizing y with
  | zero =>
    simp only [LieSubmodule.ucs_zero, LieSubmodule.mem_bot]
    exact hB.nondegenerate y fun z => by rw [hB.symm]; exact hy z (by simp)
  | succ k ih =>
    rw [mem_ucs_succ]
    intro x
    refine ih _ fun z hz => ?_
    rw [← hB.invariant]
    apply hy
    rw [lowerCentralSeries_succ, ← lie_skew]
    exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz)

/-- `C^{k+1}` is orthogonal to `Z_k`. -/
lemma lcs_orth_ucs {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B) (k : ℕ) :
    ∀ a ∈ lowerCentralSeries K L L k, ∀ z ∈ (⊥ : LieSubmodule K L L).ucs k, B a z = 0 := by
  induction k with
  | zero =>
    intro a _ z hz
    simp only [LieSubmodule.ucs_zero, LieSubmodule.mem_bot] at hz
    simp [hz]
  | succ k ih =>
    intro a ha z hz
    rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, -, n, hn, rfl⟩ := h
      rw [← lie_skew, map_neg, LinearMap.neg_apply, hB.invariant,
        ih n hn _ (mem_ucs_succ.1 hz x), neg_zero]
    | zero => simp
    | add _ _ _ _ h h' => simp [h, h']
    | smul c _ _ h => simp [h]

/-- If `C^{2m} = 0` then `dim n ≤ dim n/C^m + dim n/C^{m+1}`. -/
theorem finrank_le_quotients [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (m : ℕ) (hm : 1 ≤ m) (h : lowerCentralSeries K L L (2 * m - 1) = ⊥) :
    finrank K L ≤ finrank K (L ⧸ (lowerCentralSeries K L L (m - 1)).toSubmodule) +
      finrank K (L ⧸ (lowerCentralSeries K L L m).toSubmodule) := by
  set A := (lowerCentralSeries K L L (m - 1)).toSubmodule with hA
  set C := (lowerCentralSeries K L L m).toSubmodule with hC
  set Z := ((⊥ : LieSubmodule K L L).ucs (m - 1)).toSubmodule with hZ
  have h1 : C ≤ Z := lcs_le_ucs m (m - 1) (by rwa [show m + (m - 1) = 2 * m - 1 by omega])
  -- `B` embeds `C^m` into the dual of `L ⧸ Z_{m-1}`
  have h2 : finrank K A ≤ finrank K (L ⧸ Z) := by
    have hker : ∀ a : A, Z ≤ LinearMap.ker (B (a : L)) := by
      intro a z hz
      exact lcs_orth_ucs hB (m - 1) a a.2 z hz
    let f : A →ₗ[K] Dual K (L ⧸ Z) :=
      { toFun := fun a => Z.liftQ (B (a : L)) (hker a)
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      apply Subtype.ext
      refine hB.nondegenerate _ fun y => ?_
      simpa [f] using LinearMap.congr_fun ha (Submodule.Quotient.mk y)
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hf
  have h3 := Submodule.finrank_quotient_add_finrank A
  have h4 := Submodule.finrank_quotient_add_finrank C
  have h5 := Submodule.finrank_quotient_add_finrank Z
  have h6 := Submodule.finrank_mono h1
  omega

end Quadratic

end MaximalQuadratic

end
