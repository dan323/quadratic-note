import QuadraticNote.Classification.SmallCases
import QuadraticNote.Classification.Orthogonal

/-!
# Dimension 13

For `(d, m) = (2, 4)` the degree `4` carries the discriminant form `q0` of binary quadratics, and
graded algebras correspond to self-adjoint operators `opA` up to similarity and a scalar
(`classification_two_four`). Every Jordan type occurs (`jordan_types_occur`).
-/

open LieModule Module Matrix

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

local notation "x" => gen K
local notation "word" => wrd K

/-! ### The symmetric square -/

/-- The discriminant form. -/
def q0 : Matrix (Fin 3) (Fin 3) K := !![0, 0, -2; 0, 1, 0; -2, 0, 0]

/-- The action of a `2 × 2` matrix on binary quadratics. -/
def sym2 (G : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![G 0 0 ^ 2, G 0 0 * G 0 1, G 0 1 ^ 2;
    2 * G 0 0 * G 1 0, G 0 0 * G 1 1 + G 0 1 * G 1 0, 2 * G 0 1 * G 1 1;
    G 1 0 ^ 2, G 1 0 * G 1 1, G 1 1 ^ 2]

lemma sym2_mul (G H : Matrix (Fin 2) (Fin 2) K) : sym2 (G * H) = sym2 G * sym2 H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

lemma sym2_one : sym2 (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2]

lemma sym2_smul (c : K) (G : Matrix (Fin 2) (Fin 2) K) : sym2 (c • G) = c ^ 2 • sym2 G := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2] <;> ring

/-- `sym2 G` multiplies the discriminant form by `(det G)²`. -/
lemma sym2_isometry (G : Matrix (Fin 2) (Fin 2) K) :
    (sym2 G)ᵀ * q0 * sym2 G = G.det ^ 2 • q0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2, q0, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_two] <;> ring

lemma det_sym2 (G : Matrix (Fin 2) (Fin 2) K) : (sym2 G).det = G.det ^ 3 := by
  simp [sym2, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

lemma q0_transpose : (q0 : Matrix (Fin 3) (Fin 3) K)ᵀ = q0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q0]

lemma det_q0 : (q0 : Matrix (Fin 3) (Fin 3) K).det = -4 := by
  simp [q0, Matrix.det_fin_three]
  ring

/-- Every element of `SO(q0)` is the symmetric square of an element of `SL₂`. -/
lemma sym2_surjective [IsAlgClosed K] [CharZero K] (O : Matrix (Fin 3) (Fin 3) K)
    (hO : Oᵀ * q0 * O = q0) (dO : O.det = 1) :
    ∃ G : Matrix (Fin 2) (Fin 2) K, G.det = 1 ∧ sym2 G = O := by
  have entry : ∀ (M : Matrix (Fin 3) (Fin 3) K), Mᵀ * q0 * M = q0 → ∀ i j,
      -2 * (M 0 i * M 2 j) + M 1 i * M 1 j - 2 * (M 2 i * M 0 j) = q0 i j := by
    intro M hM i j
    conv_rhs => rw [← hM]
    simp [q0, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have sq : ∀ z : K, ∃ r, r ^ 2 = z := fun z => IsAlgClosed.exists_pow_nat_eq z (by norm_num)
  -- the first column is an isotropic vector, hence a square
  have h00 : O 1 0 ^ 2 = 4 * (O 0 0 * O 2 0) := by
    have := entry O hO 0 0
    simp [q0] at this
    linear_combination this
  have nz : ¬(O 0 0 = 0 ∧ O 2 0 = 0) := by
    rintro ⟨h0, h2⟩
    have h1 : O 1 0 = 0 := by simpa [h0] using h00
    have : O.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 fun i => by
      fin_cases i <;> assumption
    rw [dO] at this
    exact one_ne_zero this
  obtain ⟨p, r, hp, hr, hpr⟩ : ∃ p r : K, p ^ 2 = O 0 0 ∧ r ^ 2 = O 2 0 ∧ 2 * p * r = O 1 0 := by
    obtain ⟨p, hp⟩ := sq (O 0 0)
    by_cases p0 : p = 0
    · obtain ⟨r, hr⟩ := sq (O 2 0)
      have h0 : O 0 0 = 0 := by rw [← hp, p0, zero_pow two_ne_zero]
      have h1 : O 1 0 = 0 := by simpa [h0] using h00
      exact ⟨p, r, hp, hr, by rw [p0, h1]; ring⟩
    · have e : 2 * p * (O 1 0 / (2 * p)) = O 1 0 := by field_simp
      refine ⟨p, O 1 0 / (2 * p), hp, ?_, e⟩
      rw [div_pow, div_eq_iff (by simp [p0]), mul_pow, hp, h00]
      ring
  obtain ⟨q, s, hqs⟩ : ∃ q s : K, p * s - q * r = 1 := by
    by_cases p0 : p = 0
    · have r0 : r ≠ 0 := fun r0 => nz ⟨by rw [← hp, p0]; ring, by rw [← hr, r0]; ring⟩
      exact ⟨-r⁻¹, 0, by field_simp; ring⟩
    · exact ⟨0, p⁻¹, by field_simp; ring⟩
  set H : Matrix (Fin 2) (Fin 2) K := !![p, q; r, s] with hH
  have dH : H.det = 1 := by rw [hH, Matrix.det_fin_two_of]; exact hqs
  have uH : IsUnit H.det := by rw [dH]; exact isUnit_one
  -- after composing with `H⁻¹` the first basis vector is fixed
  have step : ∀ (G : Matrix (Fin 2) (Fin 2) K), G.det = 1 → ∀ (M : Matrix (Fin 3) (Fin 3) K),
      Mᵀ * q0 * M = q0 → M.det = 1 →
      (sym2 G * M)ᵀ * q0 * (sym2 G * M) = q0 ∧ (sym2 G * M).det = 1 := by
    intro G dG M hM dM
    refine ⟨?_, by rw [Matrix.det_mul, det_sym2, dG, dM, one_pow, one_mul]⟩
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc q0,
      ← Matrix.mul_assoc (sym2 G)ᵀ, ← Matrix.mul_assoc (sym2 G)ᵀ, sym2_isometry, dG, one_pow,
      one_smul, ← Matrix.mul_assoc, hM]
  have inv2 : ∀ G : Matrix (Fin 2) (Fin 2) K, G.det = 1 →
      G⁻¹.det = 1 ∧ sym2 G * sym2 G⁻¹ = 1 := by
    intro G dG
    refine ⟨by rw [Matrix.det_nonsing_inv, dG, Ring.inverse_one], ?_⟩
    rw [← sym2_mul, Matrix.mul_nonsing_inv _ (by rw [dG]; exact isUnit_one), sym2_one]
  set M1 := sym2 H⁻¹ * O with hM1
  obtain ⟨o1, d1⟩ := step H⁻¹ (inv2 H dH).1 O hO dO
  rw [← hM1] at o1 d1
  have col0 : ∀ i, M1 i 0 = (1 : Matrix (Fin 3) (Fin 3) K) i 0 := by
    have c : ∀ i, O i 0 = sym2 H i 0 := by
      intro i; fin_cases i <;> simp [sym2, hH, hp, hr, hpr]
    have : ∀ i, M1 i 0 = (sym2 H⁻¹ * sym2 H) i 0 := by
      intro i
      rw [hM1, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [c]
    intro i
    rw [this, ← sym2_mul, Matrix.nonsing_inv_mul _ uH, sym2_one]
  have c00 : M1 0 0 = 1 := by simpa using col0 0
  have c10 : M1 1 0 = 0 := by simpa using col0 1
  have c20 : M1 2 0 = 0 := by simpa using col0 2
  -- the last column
  have h22 : M1 2 2 = 1 := by
    have := entry M1 o1 0 2
    rw [c00, c10, c20] at this
    simp [q0] at this
    linear_combination this
  set t := M1 1 2 / 2 with ht
  have h12 : M1 1 2 = 2 * t := by rw [ht]; ring
  have h02 : M1 0 2 = t ^ 2 := by
    have := entry M1 o1 2 2
    rw [h22, h12] at this
    simp [q0] at this
    linear_combination (-1 / 4 : K) * this
  set U : Matrix (Fin 2) (Fin 2) K := !![1, t; 0, 1] with hU
  have dU : U.det = 1 := by rw [hU, Matrix.det_fin_two_of]; ring
  have uU : IsUnit U.det := by rw [dU]; exact isUnit_one
  set M2 := sym2 U⁻¹ * M1 with hM2
  obtain ⟨o2, d2⟩ := step U⁻¹ (inv2 U dU).1 M1 o1 d1
  rw [← hM2] at o2 d2
  have cols : ∀ i j, j ≠ 1 → M2 i j = (1 : Matrix (Fin 3) (Fin 3) K) i j := by
    intro i j hj
    have c : ∀ k, M1 k j = sym2 U k j := by
      intro k
      fin_cases j
      · fin_cases k <;> simp [sym2, hU, c00, c10, c20]
      · exact absurd rfl hj
      · fin_cases k <;> simp [sym2, hU, h02, h12, h22]
    have : M2 i j = (sym2 U⁻¹ * sym2 U) i j := by
      rw [hM2, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [c]
    rw [this, ← sym2_mul, Matrix.nonsing_inv_mul _ uU, sym2_one]
  have e00 : M2 0 0 = 1 := by simpa using cols 0 0 (by decide)
  have e10 : M2 1 0 = 0 := by simpa using cols 1 0 (by decide)
  have e20 : M2 2 0 = 0 := by simpa using cols 2 0 (by decide)
  have e02 : M2 0 2 = 0 := by simpa [Matrix.one_apply] using cols 0 2 (by decide)
  have e12 : M2 1 2 = 0 := by simpa [Matrix.one_apply] using cols 1 2 (by decide)
  have e22 : M2 2 2 = 1 := by simpa using cols 2 2 (by decide)
  have e21 : M2 2 1 = 0 := by
    have := entry M2 o2 0 1
    rw [e00, e10, e20] at this
    simpa [q0] using this
  have e01 : M2 0 1 = 0 := by
    have := entry M2 o2 2 1
    rw [e02, e12, e22] at this
    simpa [q0] using this
  have e11 : M2 1 1 = 1 := by
    rw [Matrix.det_fin_three, e00, e10, e20, e02, e12, e22, e21, e01] at d2
    linear_combination d2
  have M21 : M2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e10, e20, e02, e12, e22, e21, e01, e11]
  have M1U : M1 = sym2 U := by
    have := congrArg (fun M => sym2 U * M) M21
    simp only [hM2, ← Matrix.mul_assoc, (inv2 U dU).2, Matrix.one_mul, Matrix.mul_one] at this
    exact this
  refine ⟨H * U, by rw [Matrix.det_mul, dH, dU, one_mul], ?_⟩
  rw [sym2_mul, ← M1U, hM1, ← Matrix.mul_assoc, (inv2 H dH).2, Matrix.one_mul]

/-! ### The middle degree -/

/-- Basis words of the degree `4` on two generators. -/
def w24 : Fin 3 → List (Fin 2) := ![[0, 0, 0, 1], [1, 0, 0, 1], [1, 1, 0, 1]]

lemma w24_length : ∀ i, (w24 i).length = 4 := by decide

/-- The one linear relation among the words of length `4`. -/
lemma jacobi01 : ⁅(x 0 : F K 2), ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), (x 1 : F K 2)⁆⁆⁆ =
    ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), ⁅(x 0 : F K 2), (x 1 : F K 2)⁆⁆⁆ := by
  rw [leibniz_lie, lie_self, zero_add]

lemma span24 (l : List (Fin 2)) (hl : l.length = 4) :
    (word l : F K 2) ∈ Submodule.span K (Set.range fun i => (word (w24 i) : F K 2)) := by
  obtain ⟨a, l, rfl⟩ := List.exists_of_length_succ l hl
  obtain ⟨b, c, e, rfl⟩ := List.length_eq_three.1 (show l.length = 3 by simpa using hl)
  have h0 : ⁅(x 0 : F K 2), ⁅(x 0 : F K 2), ⁅(x 0 : F K 2), (x 1 : F K 2)⁆⁆⁆ ∈
      Submodule.span K (Set.range fun i => (word (w24 i) : F K 2)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), ⁅(x 0 : F K 2), (x 1 : F K 2)⁆⁆⁆ ∈
      Submodule.span K (Set.range fun i => (word (w24 i) : F K 2)) :=
    Submodule.subset_span ⟨1, rfl⟩
  have h2 : ⁅(x 1 : F K 2), ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), (x 1 : F K 2)⁆⁆⁆ ∈
      Submodule.span K (Set.range fun i => (word (w24 i) : F K 2)) :=
    Submodule.subset_span ⟨2, rfl⟩
  have s : ⁅(x 1 : F K 2), (x 0 : F K 2)⁆ = -⁅(x 0 : F K 2), (x 1 : F K 2)⁆ := (lie_skew _ _).symm
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp only [wrd, Fin.zero_eta, Fin.mk_one, lie_self, lie_zero, zero_mem, s, lie_neg,
      neg_mem_iff, jacobi01] <;> assumption

variable [CharZero K]

set_option maxHeartbeats 2000000 in
-- products of two brackets of length four have 64 terms
/-- Every symmetric matrix is a Gram matrix on `w24`. -/
lemma surj24 (S : Matrix (Fin 3) (Fin 3) K) (hS : S.IsSymm) :
    ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 4 Φ ∧
      ∀ i j, Φ (word (w24 i)) (word (w24 j)) = S i j := by
  refine ⟨_, isDegForm_cyc (m := 4) (d := 2)
    ![-S 0 0 / 2, S 0 1 / 2, 2 / 3 * S 0 2 - 7 / 6 * S 1 1, 1 / 3 * S 0 2 - 1 / 3 * S 1 1,
      S 1 2 / 2, -S 2 2 / 2]
    ![[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1, 1, 1]]
    (fun i => by fin_cases i <;> rfl), fun i j => ?_⟩
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have h20 : S 2 0 = S 0 2 := hS.apply 0 2
  have h21 : S 2 1 = S 1 2 := hS.apply 1 2
  fin_cases i <;> fin_cases j <;>
    simp +decide [w24, wrd, cycForm_apply, α_x, t, Ring.lie_def, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, tau_single, cyc, Fin.sum_univ_six, h10, h20, h21] <;> ring

omit [CharZero K] in
/-- `g` acts on the middle degree by `det g` times its symmetric square. -/
lemma lin24 (G : Matrix (Fin 2) (Fin 2) K) (i : Fin 3) :
    lin (Matrix.toLin' G) (word (w24 i)) = ∑ j, (G.det • sym2 G) j i • (word (w24 j) : F K 2) := by
  set z : F K 2 := ⁅(x 0 : F K 2), (x 1 : F K 2)⁆ with hz
  have gz : lin (Matrix.toLin' G) z = G.det • z := lin22 G
  have w0 : (word (w24 0) : F K 2) = ⁅(x 0 : F K 2), ⁅(x 0 : F K 2), z⁆⁆ := rfl
  have w1 : (word (w24 1) : F K 2) = ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), z⁆⁆ := rfl
  have w2 : (word (w24 2) : F K 2) = ⁅(x 1 : F K 2), ⁅(x 1 : F K 2), z⁆⁆ := rfl
  have j : ⁅(x 0 : F K 2), ⁅(x 1 : F K 2), z⁆⁆ = ⁅(x 1 : F K 2), ⁅(x 0 : F K 2), z⁆⁆ := jacobi01
  fin_cases i <;>
  · simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w0, w1, w2,
      LieHom.map_lie, gz, lin_gen, vec_two, add_lie, lie_add, smul_lie, lie_smul, j, smul_add,
      sym2, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul]
    module

/-! ### The classification -/

/-- The operator `A` with `Φ (u, v) = q0 (A u, v)` on the basis `b`. -/
def opA (b : Basis (Fin 3) K (deg K 2 4)) (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) :
    Matrix (Fin 3) (Fin 3) K := q0⁻¹ * gram b Φ

lemma q0_mul_opA (b : Basis (Fin 3) K (deg K 2 4)) (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) :
    q0 * opA b Φ = gram b Φ := by
  rw [opA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv, Matrix.one_mul]
  rw [det_q0]
  exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (by norm_num))

/-- The operator of a form is self-adjoint for `q0`. -/
lemma opA_selfAdjoint (b : Basis (Fin 3) K (deg K 2 4)) {Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (h : IsDegForm 4 Φ) : (opA b Φ)ᵀ * q0 = q0 * opA b Φ := by
  have := congrArg Matrix.transpose (q0_mul_opA b Φ)
  rw [Matrix.transpose_mul, q0_transpose] at this
  rw [this, q0_mul_opA]
  ext i j
  rw [Matrix.transpose_apply, gram_apply, gram_apply, h.symm]

/-- **Dimension 13.** Graded algebras correspond to similarity classes of `A` up to a scalar. -/
theorem classification_two_four [IsAlgClosed K] {Φ Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K}
    (h1 : IsDegForm 4 Φ) (n1 : MidNondeg 4 Φ) (h2 : IsDegForm 4 Ψ)
    (b : Basis (Fin 3) K (deg K 2 4)) (hb : ∀ i, (b i : F K 2) = word (w24 i)) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) ↔
      ∃ (c : K) (P : Matrix (Fin 3) (Fin 3) K), c ≠ 0 ∧ P.det ≠ 0 ∧
        P * opA b Φ = c • (opA b Ψ * P) := by
  have uq : IsUnit (q0 : Matrix (Fin 3) (Fin 3) K).det := by
    rw [det_q0]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (by norm_num))
  have uQ := (Matrix.isUnit_iff_isUnit_det (q0 : Matrix (Fin 3) (Fin 3) K)).2 uq
  -- the matrix of `rho g`
  have mat : ∀ G : Matrix (Fin 2) (Fin 2) K,
      LinearMap.toMatrix b b (rho 4 (Matrix.toLin' G)) = G.det • sym2 G := by
    intro G
    have e : ∀ i, rho 4 (Matrix.toLin' G) (b i) = ∑ j, (G.det • sym2 G) j i • b j := by
      intro i
      apply Subtype.ext
      rw [rho_apply, hb, lin24]
      simp [hb]
    ext i j
    rw [LinearMap.toMatrix_apply, e, b.repr_sum_self]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (isometric_iff le_rfl (by omega) h1 n1 h2).1 h
    set G := LinearMap.toMatrix' g.toLinearMap with hG
    have gG : g.toLinearMap = Matrix.toLin' G := (LinearMap.mulVecLin_toMatrix' _).symm
    have dG : G.det ≠ 0 := by
      rw [hG, LinearMap.det_toMatrix']; exact (LinearEquiv.isUnit_det' g).ne_zero
    have pull := gram_pull b (Φ := Φ) (Ψ := Ψ) (rho 4 g.toLinearMap) (fun u v => hg u v)
    rw [gG, mat] at pull
    have iso := sym2_isometry G
    refine ⟨G.det ^ 4, sym2 G, pow_ne_zero _ dG, by rw [det_sym2]; exact pow_ne_zero _ dG, ?_⟩
    have dS : IsUnit ((sym2 G)ᵀ * q0).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, det_sym2]
      exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ dG)).mul uq
    refine ((Matrix.isUnit_iff_isUnit_det _).2 dS).mul_left_cancel ?_
    have e : (sym2 G)ᵀ * q0 * (opA b Ψ * sym2 G) = (sym2 G)ᵀ * gram b Ψ * sym2 G := by
      rw [← q0_mul_opA b Ψ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, iso, Matrix.smul_mul, q0_mul_opA, pull]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e]
    congr 1
    ring
  · rintro ⟨c, P, c0, dP, h⟩
    set B := c • opA b Ψ with hB
    have sB : Bᵀ * q0 = q0 * B := by
      rw [hB, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, opA_selfAdjoint b h2]
    obtain ⟨O, oO, hO⟩ := exists_orthogonal_conj q0 (opA b Φ) B P uq.ne_zero q0_transpose
      (opA_selfAdjoint b h1) sB dP (by rw [h, hB, Matrix.smul_mul])
    -- make the determinant one
    obtain ⟨O, oO, hO, dO⟩ : ∃ O : Matrix (Fin 3) (Fin 3) K,
        Oᵀ * q0 * O = q0 ∧ O * opA b Φ = B * O ∧ O.det = 1 := by
      have d2 : O.det ^ 2 = 1 := by
        have := congrArg Matrix.det oO
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
        exact mul_right_cancel₀ uq.ne_zero (by rw [one_mul]; linear_combination this)
      rcases sq_eq_one_iff.1 d2 with d | d
      · exact ⟨O, oO, hO, d⟩
      refine ⟨-O, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, oO]
      · rw [Matrix.neg_mul, Matrix.mul_neg, hO]
      · rw [Matrix.det_neg, d]; norm_num
    obtain ⟨G, dG, sG⟩ := sym2_surjective O oO dO
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 8) (by norm_num)
    have l0 : l ≠ 0 := by
      rintro rfl
      exact c0 (by rw [← hl, zero_pow (by norm_num)])
    have dlG : (l • G).det = l ^ 2 := by
      rw [Matrix.det_smul, dG, mul_one, Fintype.card_fin]
    have uG : IsUnit (l • G).det := by rw [dlG]; exact isUnit_iff_ne_zero.2 (pow_ne_zero _ l0)
    have : Invertible (l • G) := (l • G).invertibleOfIsUnitDet uG
    refine (isometric_iff le_rfl (by omega) h1 n1 h2).2
      ⟨Matrix.toLinearEquiv' (l • G) this, fun u v => ?_⟩
    have e : (Matrix.toLinearEquiv' (l • G) this).toLinearMap = Matrix.toLin' (l • G) := rfl
    have T : LinearMap.toMatrix b b (rho 4 (Matrix.toLin' (l • G))) = l ^ 4 • O := by
      rw [mat, dlG, sym2_smul, sG, smul_smul, ← pow_add]
    have gr : gram b (pull (Matrix.toLin' (l • G)) Ψ) = gram b Φ := by
      have := gram_pull b (Φ := pull (Matrix.toLin' (l • G)) Ψ) (Ψ := Ψ)
        (rho 4 (Matrix.toLin' (l • G))) (fun _ _ => rfl)
      rw [this, T, ← q0_mul_opA b Ψ, ← q0_mul_opA b Φ]
      have key : q0 * B * O = q0 * O * opA b Φ := by
        rw [Matrix.mul_assoc, ← hO, ← Matrix.mul_assoc]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← pow_add, show 4 + 4 = 8 from rfl, hl]
      calc c • (Oᵀ * (q0 * opA b Ψ) * O) = Oᵀ * (q0 * B * O) := by
            rw [hB]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Oᵀ * q0 * O * opA b Φ := by rw [key]; simp only [Matrix.mul_assoc]
        _ = q0 * opA b Φ := by rw [oO]
    have all : Φ = pull (Matrix.toLin' (l • G)) Ψ := by
      refine eq_of_middle h1 (h2.pull _) fun u hu v hv => ?_
      have := (LinearMap.BilinForm.toMatrix b).injective gr
      exact (LinearMap.congr_fun (LinearMap.congr_fun this ⟨u, hu⟩) ⟨v, hv⟩).symm
    rw [e, all, pull_apply]

/-! ### All the classes occur -/

/-- Every symmetric form on the middle degree is the middle block of a form of degree `8`. -/
theorem all_middle_forms_two_four :
    (∃ b : Basis (Fin 3) K (deg K 2 4), ∀ i, (b i : F K 2) = word (w24 i)) ∧
      ∀ β : LinearMap.BilinForm K (deg K 2 4), (∀ u v, β u v = β v u) →
        ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 4 Φ ∧ ∀ u v : deg K 2 4, Φ u v = β u v := by
  obtain ⟨b, hb⟩ := exists_basis_of_words (K := K) w24 w24_length span24 surj24
  exact ⟨⟨b, hb⟩, exists_form_of_surj b fun S hS => by simpa only [hb] using surj24 S hS⟩

/-- Every invertible `q0`-self-adjoint matrix is the operator of some form. -/
theorem exists_opA (b : Basis (Fin 3) K (deg K 2 4)) (hb : ∀ i, (b i : F K 2) = word (w24 i))
    (A : Matrix (Fin 3) (Fin 3) K) (hA : Aᵀ * q0 = q0 * A) (dA : A.det ≠ 0) :
    ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 4 Φ ∧ MidNondeg 4 Φ ∧ opA b Φ = A := by
  have sym : (q0 * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, q0_transpose, hA]
  obtain ⟨Φ, h, e⟩ := surj24 _ sym
  have gr : gram b Φ = q0 * A := by
    ext i j
    rw [gram_apply, hb, hb, e]
  have dq : (q0 : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
    rw [det_q0]; exact neg_ne_zero.2 (by norm_num)
  have nd : (gram b Φ).det ≠ 0 := by rw [gr, Matrix.det_mul]; exact mul_ne_zero dq dA
  refine ⟨Φ, h, fun u hu h0 => ?_, ?_⟩
  · have := ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).2 nd).1 ⟨u, hu⟩
      fun v => h0 v v.2
    exact congrArg Subtype.val this
  · rw [opA, gr, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 dq),
      Matrix.one_mul]

/-- All three Jordan types occur. -/
theorem jordan_types_occur (b : Basis (Fin 3) K (deg K 2 4))
    (hb : ∀ i, (b i : F K 2) = word (w24 i)) (a c e : K) (a0 : a ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0) :
    ∀ J ∈ [!![a, 0, 0; 0, c, 0; 0, 0, e], !![a, 1, 0; 0, a, 0; 0, 0, c],
        !![a, 1, 0; 0, a, 1; 0, 0, a]],
      ∃ (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (_ : IsDegForm 4 Φ), MidNondeg 4 Φ ∧
        ∃ V : Matrix (Fin 3) (Fin 3) K, V.det ≠ 0 ∧ opA b Φ * V = V * J := by
  have mk : ∀ (A V J : Matrix (Fin 3) (Fin 3) K), Aᵀ * q0 = q0 * A → A.det ≠ 0 → V.det ≠ 0 →
      A * V = V * J → ∃ (Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K) (_ : IsDegForm 4 Φ), MidNondeg 4 Φ ∧
        ∃ V : Matrix (Fin 3) (Fin 3) K, V.det ≠ 0 ∧ opA b Φ * V = V * J := by
    intro A V J hA dA dV h
    obtain ⟨Φ, hΦ, n, e⟩ := exists_opA b hb A hA dA
    exact ⟨Φ, hΦ, n, V, dV, by rw [e, h]⟩
  intro J hJ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
  rcases hJ with rfl | rfl | rfl
  · refine mk !![(c + e) / 2, 0, (c - e) / 2; 0, a, 0; (c - e) / 2, 0, (c + e) / 2]
      !![0, 1, 1; 1, 0, 0; 0, 1, -1] _ ?_ ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [q0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · have : (!![(c + e) / 2, 0, (c - e) / 2; 0, a, 0; (c - e) / 2, 0, (c + e) / 2]).det =
          a * c * e := by
        simp [Matrix.det_fin_three]; ring
      rw [this]; exact mul_ne_zero (mul_ne_zero a0 c0) e0
    · simp [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · refine mk !![a, 0, 1; 0, c, 0; 0, 0, a] !![1, 0, 0; 0, 0, 1; 0, 1, 0] _ ?_ ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [q0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · simp [Matrix.det_fin_three, a0, c0]
    · simp [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · refine mk !![a, 1, 0; 0, a, -2; 0, 0, a] !![1, 0, 0; 0, 1, 0; 0, 0, -1 / 2] _ ?_ ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [q0, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · simp [Matrix.det_fin_three, a0]
    · simp [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end MaximalQuadratic

end
