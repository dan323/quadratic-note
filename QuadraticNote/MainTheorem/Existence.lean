import QuadraticNote.MainTheorem.DegreeForm
import QuadraticNote.MainTheorem.TraceForm

/-!
# Existence of a form of degree `2m`

The coefficient of total degree `2m` of the trace form is a form of degree `2m` which is
nondegenerate in the middle (`exists_degForm`). So the algebras of part (b) exist.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

open Matrix Polynomial

variable {m : ℕ}

/-- The representation `σ` with the degree recorded by a variable `X`. -/
def ρ : F K d →ₗ⁅K⁆ Matrix (W d m) (W d m) K[X] :=
  FreeLieAlgebra.lift K fun i => (X : K[X]) • (Y K[X] i)

lemma ρ_x (i : Fin d) : ρ (m := m) (x i : F K d) = (X : K[X]) • Y K[X] i :=
  FreeLieAlgebra.lift_of_apply _ _

/-- The trace form of `ρ`, restricted to total degree `2m`. -/
def traceForm : F K d →ₗ[K] F K d →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v => -(trace (ρ (m := m) u * ρ v)).coeff (2 * m))
    (fun a b c => by
      simp only [map_add, Matrix.add_mul, trace_add, Polynomial.coeff_add, neg_add])
    (fun c a b => by
      simp only [map_smul, Matrix.smul_mul, trace_smul, AddMonoidAlgebra.coeff_smul_apply, smul_neg])
    (fun a b c => by
      simp only [map_add, Matrix.mul_add, trace_add, Polynomial.coeff_add, neg_add])
    (fun c a b => by
      simp only [map_smul, Matrix.mul_smul, trace_smul, AddMonoidAlgebra.coeff_smul_apply, smul_neg])

lemma traceForm_apply (u v : F K d) : traceForm (m := m) u v = -(trace (ρ (m := m) u * ρ v)).coeff (2 * m) := rfl

lemma traceForm_symm (u v : F K d) : traceForm (m := m) u v = traceForm (m := m) v u := by
  rw [traceForm_apply, traceForm_apply, trace_mul_comm]

lemma traceForm_invariant (u v w : F K d) : traceForm (m := m) ⁅u, v⁆ w = traceForm (m := m) u ⁅v, w⁆ := by
  simp only [traceForm_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  congr 2
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_cycle (ρ u) (ρ w)]

lemma ρ_of_mem {n : ℕ} {u : F K d} (hu : u ∈ deg K d n) :
    ρ (m := m) u = (X : K[X]) ^ n • (σ u).map C := by
  have hY : ∀ i : Fin d, (Y (m := m) K i).map C = Y K[X] i := by
    intro i; ext1 p q; simp [Y, apply_ite (C : K → K[X])]
  have key : ∀ l : List (Fin d), l ≠ [] →
      ρ (m := m) (word l : F K d) = (X : K[X]) ^ l.length • (σ (word l : F K d)).map C := by
    refine pos_induction (P := fun n u => ρ (m := m) u = (X : K[X]) ^ n • (σ u).map C)
      (fun i => by rw [ρ_x, σ_x, hY, pow_one]) ?_
    intro i n u _ _ ih
    rw [LieHom.map_lie, ρ_x, ih, σ_lie_x, LieRing.of_associative_ring_bracket,
      ← RingHom.mapMatrix_apply C (Y K i * _ - _), map_sub, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, hY]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      ← pow_succ, ← pow_succ', ← smul_sub]
  refine deg_induction (P := fun u => ρ (m := m) u = (X : K[X]) ^ n • (σ u).map C) (fun l hl => ?_)
    (by simp [Matrix.map_zero]) ?_ ?_ hu
  · rcases eq_or_ne l [] with rfl | h
    · simp [wrd, Matrix.map_zero]
    · exact hl ▸ key l h
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, ← RingHom.mapMatrix_apply C (σ a + σ b), map_add, smul_add]
    rfl
  · intro c a ha
    rw [map_smul, map_smul, ha]
    ext p q
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.smul_eq_C_mul,
      map_mul]
    ring_nf

lemma traceForm_of_mem {a b : ℕ} {u v : F K d} (hu : u ∈ deg K d a) (hv : v ∈ deg K d b) :
    traceForm (m := m) u v = if a + b = 2 * m then -trace (σ (m := m) u * σ v) else 0 := by
  have : trace (ρ (m := m) u * ρ v) = (X : K[X]) ^ (a + b) * C (trace (σ (m := m) u * σ v)) := by
    rw [ρ_of_mem hu, ρ_of_mem hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
      trace_smul, ← RingHom.mapMatrix_apply C (σ u), ← RingHom.mapMatrix_apply C (σ v), ← map_mul,
      smul_eq_mul]
    simp [trace, diag, RingHom.mapMatrix_apply]
  rw [traceForm_apply, this, mul_comm, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp

/-- The trace form is of degree `2m`. -/
lemma isDegForm_traceForm : IsDegForm m (traceForm (K := K) (d := d) (m := m)) where
  symm := traceForm_symm
  invariant := traceForm_invariant
  degree hu hv hab := by rw [traceForm_of_mem hu hv, ite_eq_right hab]

/-- The trace form is nondegenerate in the middle. -/
lemma midNondeg_traceForm [CharZero K] (hm : 1 ≤ m) :
    MidNondeg m (traceForm (K := K) (d := d) (m := m)) := by
  intro u hu h
  refine middle_nondegenerate hm hu fun v hv => ?_
  have := h v hv
  rwa [traceForm_of_mem hu hv, ite_eq_left (by omega), neg_eq_zero] at this

/-- A form of degree `2m`, nondegenerate in the middle, always exists. -/
theorem exists_degForm [CharZero K] (hm : 1 ≤ m) :
    ∃ Φ : F K d →ₗ[K] F K d →ₗ[K] K, IsDegForm m Φ ∧ MidNondeg m Φ :=
  ⟨traceForm, isDegForm_traceForm, midNondeg_traceForm hm⟩

end MaximalQuadratic

end
