import QuadraticNote.Classification.CyclicForm

/-!
# Dimensions 5, 8 and 9

For `(d, m) = (2, 2), (2, 3), (3, 2)` every symmetric form on the degree `m` occurs, and graded
algebras are classified up to isometry by the middle form and its determinant
(`classification_two_two`, `classification_two_three`, `classification_three_two`).
-/

open LieModule Module Matrix

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- A nondegenerate symmetric form on a nonzero space has an isometry of determinant `-1`. -/
lemma exists_reflection {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (β : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ u v, β u v = β v u)
    (hβ : ∀ u, (∀ v, β u v = 0) → u = 0) :
    ∃ r : V ≃ₗ[K] V, LinearMap.det r.toLinearMap = -1 ∧ ∀ u v, β (r u) (r v) = β u v := by
  obtain ⟨z, hz⟩ : ∃ z, β z z ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    refine hu (hβ u fun v => ?_)
    have := h (u + v)
    simp only [map_add, LinearMap.add_apply, h u, h v, zero_add, add_zero, hsymm v u] at this
    rw [← two_mul] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  set f : Dual K V := (-2 / β z z) • β z with hf
  have fz : f z = -2 := by
    rw [hf, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hz]
  set r : V →ₗ[K] V := LinearMap.transvection f z with hr
  have det : LinearMap.det r = -1 := by
    rw [hr, LinearMap.transvection.det, fz]; ring
  have iso : ∀ u v, β (r u) (r v) = β u v := by
    intro u v
    simp only [hr, LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hf, hsymm u z]
    field_simp
    ring
  have inv : ∀ u, r (r u) = u := by
    intro u
    have : f (r u) = -f u := by
      rw [hr, LinearMap.transvection.apply, map_add, map_smul, smul_eq_mul, fz]; ring
    conv_lhs => rw [hr, LinearMap.transvection.apply, ← hr, this]
    rw [hr, LinearMap.transvection.apply, neg_smul, add_neg_cancel_right]
  exact ⟨LinearEquiv.ofLinearMap r r (LinearMap.ext inv) (LinearMap.ext inv), det, iso⟩

omit [CharZero K] in
/-- The Gram determinant of a form nondegenerate in the middle is nonzero. -/
lemma det_gram_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    {Φ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ) (n : MidNondeg m Φ) :
    (gram b Φ).det ≠ 0 := by
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact Subtype.ext (n _ u.2 fun v hv => hu ⟨v, hv⟩)
  · refine Subtype.ext (n _ u.2 fun v hv => ?_)
    rw [h.symm]
    exact hu ⟨v, hv⟩

/-- If every automorphism of the middle degree of determinant in `K^{×k}` comes from `GL_d`, the
middle form and its Gram determinant modulo `2k`-th powers classify. -/
theorem classification_of_surjective (hd : 2 ≤ d) (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (b : Basis ι K (deg K d m)) (k : ℕ)
    (hk : k * d = m * finrank K (deg K d m))
    (surj : ∀ a : Module.End K (deg K d m), (∃ c : K, c ≠ 0 ∧ LinearMap.det a = c ^ k) →
      ∃ g : (Fin d → K) ≃ₗ[K] (Fin d → K), rho m g.toLinearMap = a)
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h1 : IsDegForm m Φ) (n1 : MidNondeg m Φ)
    (h2 : IsDegForm m Ψ) (n2 : MidNondeg m Ψ) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) ↔
      (∃ a : deg K d m ≃ₗ[K] deg K d m, ∀ u v : deg K d m, Ψ (a u) (a v) = Φ u v) ∧
        ∃ c : K, c ≠ 0 ∧ (gram b Φ).det = c ^ (2 * k) * (gram b Ψ).det := by
  constructor
  · intro h
    refine ⟨middle_isometric hd hm h1 n1 h2 h, ?_⟩
    obtain ⟨k', hk', inv⟩ := det_gram_invariant (K := K) (m := m) hd hm
    have : k' = k := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (hk'.trans hk.symm)
    subst this
    -- transport the basis to an index type in `Type`
    let e := Fintype.equivFin ι
    obtain ⟨c, c0, hc⟩ := inv (b.reindex e) h1 n1 h2 h
    have re : ∀ Θ : F K d →ₗ[K] F K d →ₗ[K] K, (gram (b.reindex e) Θ).det = (gram b Θ).det := by
      intro Θ
      rw [← Matrix.det_reindex_self e (gram b Θ)]
      congr 1
      ext i j
      simp [gram_apply]
    exact ⟨c, c0, by rwa [re, re] at hc⟩
  · rintro ⟨⟨a, ha⟩, c, c0, hc⟩
    have hdet : LinearMap.det a.toLinearMap ^ 2 = (c ^ k) ^ 2 := by
      have h := det_gram_pull b a.toLinearMap (Φ := Φ) (Ψ := Ψ) ha
      rw [hc] at h
      have := mul_right_cancel₀ (det_gram_ne_zero b h2 n2) h
      rw [← this, ← pow_mul, mul_comm k]
    obtain ⟨a', ha', hd'⟩ : ∃ a' : deg K d m ≃ₗ[K] deg K d m,
        (∀ u v : deg K d m, Ψ (a' u) (a' v) = Φ u v) ∧ LinearMap.det a'.toLinearMap = c ^ k := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdet with h | h
      · exact ⟨a, ha, h⟩
      have : Nontrivial (deg K d m) :=
        ⟨⟨b (Classical.arbitrary ι), 0, b.ne_zero _⟩⟩
      obtain ⟨r, rdet, riso⟩ := exists_reflection
        (Φ.compl₁₂ (deg K d m).subtype (deg K d m).subtype) (fun u v => h1.symm _ _)
        (fun u hu => Subtype.ext (n1 _ u.2 fun v hv => hu ⟨v, hv⟩))
      refine ⟨r.trans a, fun u v => (ha _ _).trans (riso u v), ?_⟩
      rw [show (r.trans a).toLinearMap = a.toLinearMap ∘ₗ r.toLinearMap from rfl,
        LinearMap.det_comp, h, rdet, neg_mul_neg, mul_one]
    obtain ⟨g, hg⟩ := surj a'.toLinearMap ⟨c, c0, hd'⟩
    refine (isometric_iff hd hm h1 n1 h2).2 ⟨g, fun u v => ?_⟩
    have : Φ = pull g.toLinearMap Ψ := by
      refine eq_of_middle h1 (h2.pull _) fun u hu v hv => ?_
      have e : ∀ w : deg K d m, lin g.toLinearMap (w : F K d) = (a' w : F K d) := fun w => by
        rw [← rho_apply, hg]; rfl
      rw [pull_apply, e ⟨u, hu⟩, e ⟨v, hv⟩, ha' ⟨u, hu⟩ ⟨v, hv⟩]
    rw [this, pull_apply]

/-! ### The action on a basis of words -/

omit [CharZero K] in
lemma vec_two (a : Fin 2 → K) : (vec a : F K 2) = a 0 • x 0 + a 1 • x 1 := by
  rw [vec_apply, Fin.sum_univ_two]

omit [CharZero K] in
lemma vec_three (a : Fin 3 → K) : (vec a : F K 3) = a 0 • x 0 + a 1 • x 1 + a 2 • x 2 := by
  rw [vec_apply, Fin.sum_univ_three]

omit [CharZero K] in
/-- The substitution given by a matrix, on a generator. -/
lemma lin_gen (G : Matrix (Fin d) (Fin d) K) (i : Fin d) :
    lin (Matrix.toLin' G) (x i) = vec fun j => G j i := by
  rw [lin_x]
  congr 1
  funext j
  simp

omit [CharZero K] in
/-- `g ∈ GL_d` with matrix `G` acts on the basis `b` with matrix `A`. -/
lemma exists_rho_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    (a : Module.End K (deg K d m)) (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0)
    (h : ∀ i, lin (Matrix.toLin' G) (b i : F K d) =
      ∑ j, LinearMap.toMatrix b b a j i • (b j : F K d)) :
    ∃ g : (Fin d → K) ≃ₗ[K] (Fin d → K), rho m g.toLinearMap = a := by
  have : Invertible G := G.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hG)
  refine ⟨Matrix.toLinearEquiv' G this, b.ext fun i => Subtype.ext ?_⟩
  have e : (Matrix.toLinearEquiv' G this).toLinearMap = Matrix.toLin' G := rfl
  have r : a (b i) = ∑ j, LinearMap.toMatrix b b a j i • b j := by
    conv_lhs => rw [← b.sum_repr (a (b i))]
    simp [LinearMap.toMatrix_apply]
  rw [rho_apply, e, h, r]
  simp

/-! ### `d = 2`, `m = 2` -/

/-- A basis word of the degree `2` on two generators. -/
def w22 : Fin 1 → List (Fin 2) := ![[0, 1]]

lemma w22_length : ∀ i, (w22 i).length = 2 := by decide

omit [CharZero K] in
lemma span22 (l : List (Fin 2)) (hl : l.length = 2) :
    (word l : F K 2) ∈ Submodule.span K (Set.range fun i => (word (w22 i) : F K 2)) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have h0 : ⁅x 0, x 1⁆ ∈ Submodule.span K (Set.range fun i => (word (w22 i) : F K 2)) :=
    Submodule.subset_span ⟨0, rfl⟩
  fin_cases a <;> fin_cases b <;> simp only [wrd, Fin.zero_eta, Fin.mk_one, lie_self, zero_mem]
  · exact h0
  · rw [← lie_skew]; exact neg_mem h0

/-- Every symmetric matrix is a Gram matrix on `w22`. -/
lemma surj22 (S : Matrix (Fin 1) (Fin 1) K) (_ : S.IsSymm) :
    ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 2 Φ ∧
      ∀ i j, Φ (word (w22 i)) (word (w22 j)) = S i j := by
  refine ⟨_, isDegForm_cyc (m := 2) (d := 2) (fun _ : Fin 1 => -S 0 0 / 2) (fun _ => [0, 0, 1, 1])
    (fun _ => rfl), fun i j => ?_⟩
  fin_cases i; fin_cases j
  simp +decide [w22, wrd, cycForm_apply, α_x, t, Ring.lie_def, mul_sub, sub_mul,
    MonoidAlgebra.single_mul_single, tau_single, cyc]
  ring

omit [CharZero K] in
/-- `g` acts on the degree `2`, two generators, by `det g`. -/
lemma lin22 (G : Matrix (Fin 2) (Fin 2) K) :
    lin (Matrix.toLin' G) (word (w22 0)) = G.det • (word (w22 0) : F K 2) := by
  simp only [w22, Matrix.cons_val_zero, wrd, LieHom.map_lie, lin_gen, vec_two, add_lie, lie_add,
    smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add, Matrix.det_fin_two]
  rw [← lie_skew (x 1) (x 0)]
  module

/-- **Dimension 5.** -/
theorem classification_two_two {Φ Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h1 : IsDegForm 2 Φ)
    (n1 : MidNondeg 2 Φ) (h2 : IsDegForm 2 Ψ) (n2 : MidNondeg 2 Ψ)
    (b : Basis (Fin 1) K (deg K 2 2)) (hb : ∀ i, (b i : F K 2) = word (w22 i)) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) ↔
      (∃ a : deg K 2 2 ≃ₗ[K] deg K 2 2, ∀ u v : deg K 2 2, Ψ (a u) (a v) = Φ u v) ∧
        ∃ c : K, c ≠ 0 ∧ (gram b Φ).det = c ^ 2 * (gram b Ψ).det := by
  refine classification_of_surjective le_rfl (by omega) b 1 ?_ (fun a ⟨c, c0, hc⟩ => ?_)
    h1 n1 h2 n2
  · rw [finrank_eq_card_basis b]; rfl
  refine exists_rho_eq b a (Matrix.diagonal ![c, 1]) (by simpa [Fin.prod_univ_two]) fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hb, lin22, Fin.sum_univ_one, hb]
  congr 1
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one, pow_one] at hc
  simp [hc, Matrix.det_diagonal, Fin.prod_univ_two]

/-! ### `d = 2`, `m = 3` -/

/-- Basis words of the degree `3` on two generators. -/
def w23 : Fin 2 → List (Fin 2) := ![[0, 0, 1], [1, 0, 1]]

lemma w23_length : ∀ i, (w23 i).length = 3 := by decide

omit [CharZero K] in
lemma span23 (l : List (Fin 2)) (hl : l.length = 3) :
    (word l : F K 2) ∈ Submodule.span K (Set.range fun i => (word (w23 i) : F K 2)) := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
  have h0 : ⁅(x 0 : F K 2), ⁅x 0, x 1⁆⁆ ∈ Submodule.span K (Set.range fun i => (word (w23 i) : F K 2)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : ⁅(x 1 : F K 2), ⁅x 0, x 1⁆⁆ ∈ Submodule.span K (Set.range fun i => (word (w23 i) : F K 2)) :=
    Submodule.subset_span ⟨1, rfl⟩
  have s : ⁅(x 1 : F K 2), x 0⁆ = -⁅x 0, x 1⁆ := (lie_skew _ _).symm
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [wrd, Fin.zero_eta, Fin.mk_one, lie_self, lie_zero, zero_mem, s, lie_neg,
      neg_mem_iff] <;> assumption

/-- Every symmetric matrix is a Gram matrix on `w23`. -/
lemma surj23 (S : Matrix (Fin 2) (Fin 2) K) (hS : S.IsSymm) :
    ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 3 Φ ∧
      ∀ i j, Φ (word (w23 i)) (word (w23 j)) = S i j := by
  refine ⟨_, isDegForm_cyc (m := 3) (d := 2) ![S 0 0 / 2, -S 0 1 / 2, S 1 1 / 2]
    ![[0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1]]
    (fun i => by fin_cases i <;> rfl), fun i j => ?_⟩
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  fin_cases i <;> fin_cases j <;>
    simp +decide [w23, wrd, cycForm_apply, α_x, t, Ring.lie_def, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, tau_single, cyc, Fin.sum_univ_three,
      h10] <;> ring

omit [CharZero K] in
/-- `g` acts on the degree `3`, two generators, by `(det g) g`. -/
lemma lin23 (G : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    lin (Matrix.toLin' G) (word (w23 i)) = ∑ j, (G.det • G) j i • (word (w23 j) : F K 2) := by
  have s : ⁅(x 1 : F K 2), x 0⁆ = -⁅x 0, x 1⁆ := (lie_skew _ _).symm
  fin_cases i <;>
  · simp only [w23, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, wrd, LieHom.map_lie, lin_gen, vec_two, add_lie, lie_add, smul_lie,
      lie_smul, lie_self, smul_zero, add_zero, zero_add, s, lie_neg, smul_neg, smul_add,
      Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
    module

/-- **Dimension 8.** -/
theorem classification_two_three {Φ Ψ : F K 2 →ₗ[K] F K 2 →ₗ[K] K} (h1 : IsDegForm 3 Φ)
    (n1 : MidNondeg 3 Φ) (h2 : IsDegForm 3 Ψ) (n2 : MidNondeg 3 Ψ)
    (b : Basis (Fin 2) K (deg K 2 3)) (hb : ∀ i, (b i : F K 2) = word (w23 i)) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) ↔
      (∃ a : deg K 2 3 ≃ₗ[K] deg K 2 3, ∀ u v : deg K 2 3, Ψ (a u) (a v) = Φ u v) ∧
        ∃ c : K, c ≠ 0 ∧ (gram b Φ).det = c ^ 6 * (gram b Ψ).det := by
  refine classification_of_surjective le_rfl (by omega) b 3 ?_ (fun a ⟨c, c0, hc⟩ => ?_)
    h1 n1 h2 n2
  · rw [finrank_eq_card_basis b]; rfl
  set A := LinearMap.toMatrix b b a with hA
  have dA : A.det = c ^ 3 := by rw [hA, LinearMap.det_toMatrix, hc]
  have dG : (c⁻¹ • A).det = c := by
    rw [Matrix.det_smul, dA, Fintype.card_fin]; field_simp
  refine exists_rho_eq b a (c⁻¹ • A) (by rwa [dG]) fun i => ?_
  simp only [hb]
  rw [lin23, dG, smul_smul, mul_inv_cancel₀ c0, one_smul, ← hA]

/-! ### `d = 3`, `m = 2` -/

/-- Basis words of the degree `2` on three generators. -/
def w32 : Fin 3 → List (Fin 3) := ![[1, 2], [2, 0], [0, 1]]

lemma w32_length : ∀ i, (w32 i).length = 2 := by decide

omit [CharZero K] in
lemma span32 (l : List (Fin 3)) (hl : l.length = 2) :
    (word l : F K 3) ∈ Submodule.span K (Set.range fun i => (word (w32 i) : F K 3)) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
  have h0 : ⁅(x 1 : F K 3), x 2⁆ ∈ Submodule.span K (Set.range fun i => (word (w32 i) : F K 3)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : ⁅(x 2 : F K 3), x 0⁆ ∈ Submodule.span K (Set.range fun i => (word (w32 i) : F K 3)) :=
    Submodule.subset_span ⟨1, rfl⟩
  have h2 : ⁅(x 0 : F K 3), x 1⁆ ∈ Submodule.span K (Set.range fun i => (word (w32 i) : F K 3)) :=
    Submodule.subset_span ⟨2, rfl⟩
  fin_cases a <;> fin_cases b <;>
    simp only [wrd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, lie_self, zero_mem] <;>
    first
      | assumption
      | (rw [← lie_skew]; exact neg_mem (by assumption))

/-- Every symmetric matrix is a Gram matrix on `w32`. -/
lemma surj32 (S : Matrix (Fin 3) (Fin 3) K) (hS : S.IsSymm) :
    ∃ Φ : F K 3 →ₗ[K] F K 3 →ₗ[K] K, IsDegForm 2 Φ ∧
      ∀ i j, Φ (word (w32 i)) (word (w32 j)) = S i j := by
  refine ⟨_, isDegForm_cyc (m := 2) (d := 3)
    ![-S 2 2 / 2, S 1 2, -S 1 1 / 2, S 0 2, S 0 1, -S 0 0 / 2]
    ![[0, 0, 1, 1], [0, 0, 1, 2], [0, 0, 2, 2], [0, 1, 1, 2], [0, 1, 2, 2], [1, 1, 2, 2]]
    (fun i => by fin_cases i <;> rfl), fun i j => ?_⟩
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have h20 : S 2 0 = S 0 2 := hS.apply 0 2
  have h21 : S 2 1 = S 1 2 := hS.apply 1 2
  fin_cases i <;> fin_cases j <;>
    simp +decide [w32, wrd, cycForm_apply, α_x, t, Ring.lie_def, mul_sub, sub_mul,
      MonoidAlgebra.single_mul_single, tau_single, cyc, Fin.sum_univ_six,
      h10, h20, h21] <;> ring

omit [CharZero K] in
/-- `g` acts on the degree `2`, three generators, by the adjugate. -/
lemma lin32 (G : Matrix (Fin 3) (Fin 3) K) (i : Fin 3) :
    lin (Matrix.toLin' G) (word (w32 i)) = ∑ j, G.adjugate i j • (word (w32 j) : F K 3) := by
  have s10 : ⁅(x 1 : F K 3), x 0⁆ = -⁅x 0, x 1⁆ := (lie_skew _ _).symm
  have s21 : ⁅(x 2 : F K 3), x 1⁆ = -⁅x 1, x 2⁆ := (lie_skew _ _).symm
  have s02 : ⁅(x 0 : F K 3), x 2⁆ = -⁅x 2, x 0⁆ := (lie_skew _ _).symm
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;>
  · simp only [w32, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, wrd, LieHom.map_lie, lin_gen, vec_three, add_lie, lie_add, smul_lie,
      lie_smul, lie_self, smul_zero, add_zero, zero_add, s10, s21, s02, smul_neg, smul_add]
    module

/-- **Dimension 9.** -/
theorem classification_three_two {Φ Ψ : F K 3 →ₗ[K] F K 3 →ₗ[K] K} (h1 : IsDegForm 2 Φ)
    (n1 : MidNondeg 2 Φ) (h2 : IsDegForm 2 Ψ) (n2 : MidNondeg 2 Ψ)
    (b : Basis (Fin 3) K (deg K 3 2)) (hb : ∀ i, (b i : F K 3) = word (w32 i)) :
    (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) ↔
      (∃ a : deg K 3 2 ≃ₗ[K] deg K 3 2, ∀ u v : deg K 3 2, Ψ (a u) (a v) = Φ u v) ∧
        ∃ c : K, c ≠ 0 ∧ (gram b Φ).det = c ^ 4 * (gram b Ψ).det := by
  refine classification_of_surjective (by omega) (by omega) b 2 ?_ (fun a ⟨c, c0, hc⟩ => ?_)
    h1 n1 h2 n2
  · rw [finrank_eq_card_basis b]; rfl
  set A := LinearMap.toMatrix b b a with hA
  have dA : A.det = c ^ 2 := by rw [hA, LinearMap.det_toMatrix, hc]
  have uA : IsUnit A.det := isUnit_iff_ne_zero.2 (by rw [dA]; exact pow_ne_zero _ c0)
  set G : Matrix (Fin 3) (Fin 3) K := c • (A⁻¹)ᵀ with hG
  have dG : G.det = c := by
    rw [hG, Matrix.det_smul, Matrix.det_transpose, Matrix.det_nonsing_inv, dA, Fintype.card_fin,
      Ring.inverse_eq_inv']
    field_simp
  have adj : G.adjugate = Aᵀ := by
    have h1 : G * Aᵀ = c • 1 := by
      rw [hG, Matrix.smul_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ uA,
        Matrix.transpose_one]
    have h2 := congrArg (fun M => G.adjugate * M) h1
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, dG, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h2
    exact ((smul_right_injective _ c0) h2).symm
  refine exists_rho_eq b a G (by rwa [dG]) fun i => ?_
  simp only [hb]
  rw [lin32, adj, ← hA]
  rfl

/-! ### All the invariants occur -/

/-- In dimensions `5`, `8`, `9` there is a basis of words in the middle degree, and every symmetric
form on the middle degree is the middle block of a form of degree `2m`. -/
theorem all_middle_forms_two_two :
    (∃ b : Basis (Fin 1) K (deg K 2 2), ∀ i, (b i : F K 2) = word (w22 i)) ∧
      ∀ β : LinearMap.BilinForm K (deg K 2 2), (∀ u v, β u v = β v u) →
        ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 2 Φ ∧ ∀ u v : deg K 2 2, Φ u v = β u v := by
  obtain ⟨b, hb⟩ := exists_basis_of_words (K := K) w22 w22_length span22 surj22
  exact ⟨⟨b, hb⟩, exists_form_of_surj b fun S hS => by simpa only [hb] using surj22 S hS⟩

/-- For `(d, m) = (2, 3)` every symmetric form on the middle degree occurs. -/
theorem all_middle_forms_two_three :
    (∃ b : Basis (Fin 2) K (deg K 2 3), ∀ i, (b i : F K 2) = word (w23 i)) ∧
      ∀ β : LinearMap.BilinForm K (deg K 2 3), (∀ u v, β u v = β v u) →
        ∃ Φ : F K 2 →ₗ[K] F K 2 →ₗ[K] K, IsDegForm 3 Φ ∧ ∀ u v : deg K 2 3, Φ u v = β u v := by
  obtain ⟨b, hb⟩ := exists_basis_of_words (K := K) w23 w23_length span23 surj23
  exact ⟨⟨b, hb⟩, exists_form_of_surj b fun S hS => by simpa only [hb] using surj23 S hS⟩

/-- For `(d, m) = (3, 2)` every symmetric form on the middle degree occurs. -/
theorem all_middle_forms_three_two :
    (∃ b : Basis (Fin 3) K (deg K 3 2), ∀ i, (b i : F K 3) = word (w32 i)) ∧
      ∀ β : LinearMap.BilinForm K (deg K 3 2), (∀ u v, β u v = β v u) →
        ∃ Φ : F K 3 →ₗ[K] F K 3 →ₗ[K] K, IsDegForm 2 Φ ∧ ∀ u v : deg K 3 2, Φ u v = β u v := by
  obtain ⟨b, hb⟩ := exists_basis_of_words (K := K) w32 w32_length span32 surj32
  exact ⟨⟨b, hb⟩, exists_form_of_surj b fun S hS => by simpa only [hb] using surj32 S hS⟩

end MaximalQuadratic

end
