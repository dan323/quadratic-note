import QuadraticNote.FreeLie.Grading

/-!
# Derivations of the free Lie algebra

A derivation can be prescribed freely on the generators (`exists_derivation`) and is determined by
those values (`derivation_ext`). Existence is proved with pairs `u + ε u'`, where `ε² = 0`.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- Pairs `(u, u')` with the bracket of `u + ε u'`, `ε² = 0`. -/
@[ext]
structure Eps (L : Type*) where
  re : L
  im : L

section Eps

variable {L : Type*} [LieRing L] [LieAlgebra K L]

instance : Zero (Eps L) := ⟨⟨0, 0⟩⟩
instance : Add (Eps L) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Eps L) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : SMul K (Eps L) := ⟨fun c a => ⟨c • a.re, c • a.im⟩⟩

instance : AddCommGroup (Eps L) where
  add_assoc _ _ _ := Eps.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Eps.ext (zero_add _) (zero_add _)
  add_zero _ := Eps.ext (add_zero _) (add_zero _)
  add_comm _ _ := Eps.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Eps.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Bracket (Eps L) (Eps L) :=
  ⟨fun a b => ⟨⁅a.re, b.re⁆, ⁅a.re, b.im⁆ + ⁅a.im, b.re⁆⟩⟩

instance : LieRing (Eps L) where
  add_lie a b c := by
    refine Eps.ext (add_lie _ _ _) ?_
    change ⁅a.re + b.re, c.im⁆ + ⁅a.im + b.im, c.re⁆ =
      (⁅a.re, c.im⁆ + ⁅a.im, c.re⁆) + (⁅b.re, c.im⁆ + ⁅b.im, c.re⁆)
    rw [add_lie, add_lie]; abel
  lie_add a b c := by
    refine Eps.ext (lie_add _ _ _) ?_
    change ⁅a.re, b.im + c.im⁆ + ⁅a.im, b.re + c.re⁆ =
      (⁅a.re, b.im⁆ + ⁅a.im, b.re⁆) + (⁅a.re, c.im⁆ + ⁅a.im, c.re⁆)
    rw [lie_add, lie_add]; abel
  lie_self a := by
    refine Eps.ext (lie_self _) ?_
    change ⁅a.re, a.im⁆ + ⁅a.im, a.re⁆ = 0
    rw [← lie_skew a.re a.im]; abel
  leibniz_lie a b c := by
    refine Eps.ext (leibniz_lie _ _ _) ?_
    change ⁅a.re, ⁅b.re, c.im⁆ + ⁅b.im, c.re⁆⁆ + ⁅a.im, ⁅b.re, c.re⁆⁆ =
      (⁅⁅a.re, b.re⁆, c.im⁆ + ⁅⁅a.re, b.im⁆ + ⁅a.im, b.re⁆, c.re⁆) +
      (⁅b.re, ⁅a.re, c.im⁆ + ⁅a.im, c.re⁆⁆ + ⁅b.im, ⁅a.re, c.re⁆⁆)
    simp only [lie_add, add_lie]
    rw [leibniz_lie a.re b.re c.im, leibniz_lie a.re b.im c.re, leibniz_lie a.im b.re c.re]
    abel

instance : Module K (Eps L) where
  one_smul _ := Eps.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Eps.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Eps.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Eps.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Eps.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Eps.ext (zero_smul _ _) (zero_smul _ _)

instance : LieAlgebra K (Eps L) where
  lie_smul c a b := by
    refine Eps.ext (lie_smul _ _ _) ?_
    change ⁅a.re, c • b.im⁆ + ⁅a.im, c • b.re⁆ = c • (⁅a.re, b.im⁆ + ⁅a.im, b.re⁆)
    rw [lie_smul, lie_smul, smul_add]

end Eps

/-- There is a derivation of the free algebra with any prescribed values on the generators. -/
lemma exists_derivation (y : Fin d → F K d) :
    ∃ D : LieDerivation K (F K d) (F K d), ∀ i, D (x i) = y i := by
  let g : F K d →ₗ⁅K⁆ Eps (F K d) := FreeLieAlgebra.lift K fun i => ⟨x i, y i⟩
  have gx : ∀ i, g (x i) = ⟨x i, y i⟩ := fun i => FreeLieAlgebra.lift_of_apply _ _
  let re : Eps (F K d) →ₗ⁅K⁆ F K d :=
    { toFun := Eps.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := rfl }
  have hre : ∀ u, (g u).re = u := by
    intro u
    have : re.comp g = LieHom.id := FreeLieAlgebra.hom_ext fun i => by
      change (g (x i)).re = x i
      rw [gx]
    exact LieHom.congr_fun this u
  let D : F K d →ₗ[K] F K d :=
    { toFun := fun u => (g u).im
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  refine ⟨{ toLinearMap := D, leibniz' := fun a b => ?_ }, fun i => ?_⟩
  · change (g ⁅a, b⁆).im = ⁅a, (g b).im⁆ - ⁅b, (g a).im⁆
    rw [LieHom.map_lie]
    change ⁅(g a).re, (g b).im⁆ + ⁅(g a).im, (g b).re⁆ = _
    rw [hre, hre, ← lie_skew (g a).im b, sub_eq_add_neg]
  · change (g (x i)).im = y i
    rw [gx]

/-- A derivation is determined by its values on the generators. -/
lemma derivation_ext {D E : LieDerivation K (F K d) (F K d)} (h : ∀ i, D (x i) = E (x i)) :
    D = E := by
  refine LieDerivation.ext fun u => ?_
  let S : LieSubalgebra K (F K d) :=
    { carrier := {u | D u = E u}
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, map_smul, ha]
      lie_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [LieDerivation.apply_lie_eq_add, LieDerivation.apply_lie_eq_add, ha, hb] }
  exact mem_of_generators S h u

end MaximalQuadratic

end
