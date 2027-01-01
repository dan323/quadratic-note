import QuadraticNote.FreeLie.Embedding

/-!
# Linear substitutions of the generators

A linear map `g` of `K^d` induces the endomorphism `lin g` of the free Lie algebra, which preserves
the degrees. This is the action of `GL_d` under which forms are classified.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-! ### The action of linear maps of the generators -/

/-- The element of degree one with coordinates `a`. -/
def vec : (Fin d → K) →ₗ[K] F K d := ∑ i : Fin d, (LinearMap.proj i).smulRight (x i)

lemma vec_apply (a : Fin d → K) : vec a = ∑ i, a i • (x i : F K d) := by
  simp [vec]

lemma vec_single (i : Fin d) : vec (Pi.single i 1) = (x i : F K d) := by
  rw [vec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma vec_mem (a : Fin d → K) : vec a ∈ deg K d 1 := by
  rw [vec_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (x_mem i)

lemma vec_injective : Function.Injective (vec (K := K) (d := d)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  funext j
  have h := congrArg (fun u => (α (K := K) u).coeff (FreeMonoid.of j)) (LinearMap.mem_ker.1 ha)
  simp only [vec_apply, map_sum, map_smul, α_x, t, map_zero, MonoidAlgebra.coeff_zero,
    zero_apply] at h
  rw [MonoidAlgebra.coeff_sum, sum_apply, Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ hi
    have : FreeMonoid.of i ≠ FreeMonoid.of j := fun e => hi (FreeMonoid.of_injective e)
    simp [Finsupp.single_eq_of_ne this.symm]
  · simp

/-- The endomorphism of the free Lie algebra induced by a linear map of the generators. -/
def lin (g : (Fin d → K) →ₗ[K] (Fin d → K)) : F K d →ₗ⁅K⁆ F K d :=
  FreeLieAlgebra.lift K fun i => vec (g (Pi.single i 1))

lemma lin_x (g : (Fin d → K) →ₗ[K] (Fin d → K)) (i : Fin d) :
    lin g (x i) = vec (g (Pi.single i 1)) := FreeLieAlgebra.lift_of_apply _ _

lemma lin_vec (g : (Fin d → K) →ₗ[K] (Fin d → K)) (a : Fin d → K) :
    lin g (vec a) = vec (g a) := by
  have : (lin g).toLinearMap ∘ₗ vec = vec ∘ₗ g := by
    refine (Pi.basisFun K (Fin d)).ext fun i => ?_
    simp [vec_single, lin_x]
  exact LinearMap.congr_fun this a

/-- Inverse linear maps induce inverse endomorphisms. -/
lemma lin_lin {g g' : (Fin d → K) →ₗ[K] (Fin d → K)} (h : ∀ a, g (g' a) = a) (u : F K d) :
    lin g (lin g' u) = u := by
  have : (lin g).comp (lin g') = LieHom.id := FreeLieAlgebra.hom_ext fun i => by
    change lin g (lin g' (x i)) = x i
    rw [lin_x, lin_vec, h, vec_single]
  exact LieHom.congr_fun this u

/-- A linear substitution preserves the degrees. -/
lemma lin_mem (g : (Fin d → K) →ₗ[K] (Fin d → K)) {k : ℕ} {u : F K d} (hu : u ∈ deg K d k) :
    lin g u ∈ deg K d k := by
  have key : ∀ l : List (Fin d), l ≠ [] → lin g (word l) ∈ deg K d l.length := by
    refine pos_induction (P := fun n u => lin g u ∈ deg K d n)
      (fun i => by rw [lin_x]; exact vec_mem _) ?_
    intro i n u _ _ ih
    rw [LieHom.map_lie, lin_x, Nat.add_comm]
    exact lie_mem (vec_mem _) ih
  refine deg_induction (P := fun u => lin g u ∈ deg K d k) (fun l hl => ?_) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hu
  rcases eq_or_ne l [] with rfl | h
  · simp [wrd]
  · exact hl ▸ key l h

end MaximalQuadratic

end
