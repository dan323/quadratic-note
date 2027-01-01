import QuadraticNote.MainTheorem.Isometry

/-!
# The determinant invariant

`det (rho m g) = (det g)^e` with `e d = m w_m` (`det_rho`). Hence the Gram determinant of the middle
form modulo `2e`-th powers is an isometry invariant (`det_gram_invariant`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- The action of a linear map of the generators on the degree `m` part. -/
def rho (m : ℕ) (g : Module.End K (Fin d → K)) : Module.End K (deg K d m) :=
  (lin g).toLinearMap.restrict fun _ hu => lin_mem g hu

/-- `rho m g` is the restriction of `lin g`. -/
lemma rho_apply (g : Module.End K (Fin d → K)) (u : deg K d m) :
    (rho m g u : F K d) = lin g (u : F K d) := rfl

lemma lin_mul (g g' : Module.End K (Fin d → K)) (u : F K d) : lin (g * g') u = lin g (lin g' u) := by
  have : lin (g * g') = (lin g).comp (lin g') := FreeLieAlgebra.hom_ext fun i => by
    change lin (g * g') (x i) = lin g (lin g' (x i))
    rw [lin_x, lin_x, lin_vec]
    rfl
  exact LieHom.congr_fun this u

lemma lin_one (u : F K d) : lin (1 : Module.End K (Fin d → K)) u = u := by
  have : lin (1 : Module.End K (Fin d → K)) = LieHom.id := FreeLieAlgebra.hom_ext fun i => by
    change lin (1 : Module.End K (Fin d → K)) (x i) = x i
    rw [lin_x, one_apply_eq_self, vec_single]
  exact LieHom.congr_fun this u

variable (K d m) in
/-- `g ↦ det (rho m g)`. -/
def detRho : Module.End K (Fin d → K) →* K where
  toFun g := LinearMap.det (rho m g)
  map_one' := by
    have : rho m (1 : Module.End K (Fin d → K)) = 1 :=
      LinearMap.ext fun u => Subtype.ext (lin_one _)
    rw [this, map_one]
  map_mul' g g' := by
    have : rho m (g * g') = rho m g * rho m g' :=
      LinearMap.ext fun u => Subtype.ext (lin_mul g g' _)
    rw [this, map_mul]

/-- The diagonal map of the generators. -/
def diagMap (D : Fin d → K) : Module.End K (Fin d → K) := Matrix.toLinAlgEquiv' (Matrix.diagonal D)

lemma diagMap_apply (D a : Fin d → K) : diagMap D a = fun i => D i * a i := by
  funext i
  simp [diagMap, Matrix.mulVec_diagonal]

/-- A diagonal substitution multiplies a word by the product of its entries. -/
lemma lin_diag_word (D : Fin d → K) (l : List (Fin d)) :
    lin (diagMap D) (word l) = (l.map D).prod • (word l : F K d) := by
  have gx : ∀ i, lin (diagMap D) (x i) = D i • (x i : F K d) := by
    intro i
    have : diagMap D (Pi.single i 1) = D i • Pi.single i 1 := by
      rw [diagMap_apply]
      funext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [Pi.single_eq_of_ne h]
    rw [lin_x, this, map_smul, vec_single]
  induction l with
  | nil => simp [wrd]
  | cons i l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · simp [wrd, gx]
    · rw [word_cons i hl, LieHom.map_lie, gx, ih, smul_lie, lie_smul, smul_smul, List.map_cons,
        List.prod_cons]

/-- A basis of the degree `m` part consisting of words. -/
lemma exists_word_basis (K : Type*) [Field K] (d m : ℕ) :
    ∃ (w : Fin (finrank K (deg K d m)) → List (Fin d))
      (b : Basis (Fin (finrank K (deg K d m))) K (deg K d m)),
      (∀ j, (w j).length = m) ∧ ∀ j, (b j : F K d) = wrd K (w j) := by
  set s : Set (deg K d m) := {u | ∃ l : List (Fin d), l.length = m ∧ (u : F K d) = wrd K l}
    with hs
  have hspan : Submodule.span K s = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (deg K d m))
    rw [Submodule.map_subtype_top, Submodule.map_span]
    conv_rhs => rw [deg]
    congr 1
    ext u
    constructor
    · rintro ⟨v, ⟨l, hl, hv⟩, rfl⟩
      exact ⟨l, hl, hv.symm⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨_, hl ▸ word_mem l⟩, ⟨l, hl, rfl⟩, rfl⟩
  obtain ⟨f, hf, hfs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  have e : finrank K (Submodule.span K s) = finrank K (deg K d m) := by
    rw [hspan, finrank_top]
  have htop : ⊤ ≤ Submodule.span K (Set.range (f ∘ (finCongr e).symm)) := by
    rw [(finCongr e).symm.surjective.range_comp, hfs, hspan]
  let b := Basis.mk (hli.comp _ (finCongr e).symm.injective) htop
  choose w hw using fun j => hf ((finCongr e).symm j)
  exact ⟨w, b, fun j => (hw j).1, fun j => by rw [Basis.mk_apply]; exact (hw j).2⟩

/-- `det (rho m g) = det g ^ k`, where `k d = m w_m`. -/
theorem det_rho [CharZero K] (hd : 0 < d) (m : ℕ) :
    ∃ k : ℕ, k * d = m * finrank K (deg K d m) ∧
      ∀ g : Module.End K (Fin d → K), LinearMap.det g ≠ 0 →
        LinearMap.det (rho m g) = LinearMap.det g ^ k := by
  obtain ⟨w, b, hw, hb⟩ := exists_word_basis K d m
  set c : Fin d → ℕ := fun i => ∑ j, (w j).count i with hc
  have hdiag : ∀ D : Fin d → K, detRho K d m (diagMap D) = ∏ i, D i ^ c i := by
    intro D
    have : LinearMap.toMatrix b b (rho m (diagMap D)) =
        Matrix.diagonal fun j => ((w j).map D).prod := by
      ext i j
      have : rho m (diagMap D) (b j) = ((w j).map D).prod • b j :=
        Subtype.ext (by rw [rho_apply, hb, lin_diag_word, Submodule.coe_smul, hb])
      rw [LinearMap.toMatrix_apply, this, map_smul, Basis.repr_self, Matrix.diagonal_apply]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h]
    change LinearMap.det (rho m (diagMap D)) = _
    rw [← LinearMap.det_toMatrix b, this, Matrix.det_diagonal]
    have : ∀ j, ((w j).map D).prod = ∏ i, D i ^ (w j).count i := by
      intro j
      rw [Finset.prod_list_map_count]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [List.count_eq_zero.2 (by simpa using hi), pow_zero]
    simp only [this]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum _ _ _
  have two : ∀ i, detRho K d m (diagMap (Function.update 1 i 2)) = 2 ^ c i := by
    intro i
    rw [hdiag, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [Function.update_of_ne hj, Pi.one_apply, one_pow]
    · simp
  -- all letters occur equally often
  have ceq : ∀ i j, c i = c j := by
    intro i j
    let P : Module.End K (Fin d → K) := (LinearEquiv.funCongrLeft K K (Equiv.swap i j)).toLinearMap
    have PP : P * P = 1 := LinearMap.ext fun a => funext fun k => by
      simp [P, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have conj : P * diagMap (Function.update 1 i 2) * P = diagMap (Function.update 1 j 2) := by
      refine LinearMap.ext fun a => funext fun k => ?_
      simp only [mul_apply_eq_comp, P, LinearEquiv.coe_toLinearMap,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, diagMap_apply, Equiv.swap_apply_self]
      congr 1
      simp only [Function.update_apply, Pi.one_apply]
      congr 1
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have h := congrArg (detRho K d m) conj
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, PP, map_one, one_mul, two, two] at h
    have : (2 : ℕ) ^ c i = 2 ^ c j := by exact_mod_cast h
    exact Nat.pow_right_injective le_rfl this
  set k := c ⟨0, hd⟩ with hk
  have hkd : k * d = m * finrank K (deg K d m) := by
    have h1 : ∑ i, c i = k * d := by
      rw [Finset.sum_congr rfl fun i _ => ceq i ⟨0, hd⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    have h2 : ∑ i, c i = ∑ j : Fin (finrank K (deg K d m)), (w j).length := by
      simp only [hc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
      simp
    rw [← h1, h2, Finset.sum_congr rfl fun j _ => hw j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨k, hkd, fun g hg => ?_⟩
  let f : Matrix (Fin d) (Fin d) K →* K :=
    (detRho K d m).comp (Matrix.toLinAlgEquiv' (R := K) (n := Fin d)).toRingEquiv.toMonoidHom
  have key : ∀ M : Matrix (Fin d) (Fin d) K, M.det ≠ 0 → f M = M.det ^ k := by
    intro M hM
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M => f M = M.det ^ k) M hM (fun D _ => ?_) (fun t => ?_) (fun A B _ _ hA hB => ?_)
    · change detRho K d m (diagMap D) = _
      rw [hdiag, Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [ceq i ⟨0, hd⟩]
    · obtain ⟨i, j, hij, a⟩ := t
      change f (Matrix.transvection i j a) = (Matrix.transvection i j a).det ^ k
      rw [Matrix.det_transvection_of_ne _ _ hij, one_pow]
      set D := Matrix.diagonal (Function.update (1 : Fin d → K) i 2) with hD
      have comm : D * Matrix.transvection i j a = Matrix.transvection i j (a + a) * D := by
        rw [Matrix.transvection, Matrix.transvection, mul_add, add_mul, mul_one, one_mul]
        congr 1
        ext p q
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [Matrix.single_apply]
        by_cases h : i = p ∧ j = q
        · obtain ⟨rfl, rfl⟩ := h
          simp [Function.update_of_ne hij.symm, two_mul]
        · simp [h]
      have fD : f D ≠ 0 := by
        change detRho K d m (diagMap _) ≠ 0
        rw [two]
        exact pow_ne_zero _ two_ne_zero
      have h1 := congrArg f comm
      rw [map_mul, map_mul, mul_comm (f (Matrix.transvection i j (a + a)))] at h1
      have h2 := mul_left_cancel₀ fD h1
      rw [← Matrix.transvection_mul_transvection_same i j hij, map_mul] at h2
      have ne : f (Matrix.transvection i j a) ≠ 0 := by
        refine left_ne_zero_of_mul_eq_one (b := f (Matrix.transvection i j (-a))) ?_
        rw [← map_mul, Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
          Matrix.transvection_zero, map_one]
      exact mul_right_cancel₀ ne (by rw [one_mul]; exact h2.symm)
    · rw [map_mul, hA, hB, Matrix.det_mul, mul_pow]
  have := key (LinearMap.toMatrixAlgEquiv' g) (by
    change (LinearMap.toMatrix' g).det ≠ 0
    rwa [LinearMap.det_toMatrix'])
  change detRho K d m (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' g)) =
    (LinearMap.toMatrix' g).det ^ k at this
  rwa [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearMap.det_toMatrix'] at this

/-! ### The Gram determinant -/

/-- The Gram matrix of the middle form in a basis of the degree `m` part. -/
def gram {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Matrix ι ι K :=
  LinearMap.BilinForm.toMatrix b (Φ.compl₁₂ (deg K d m).subtype (deg K d m).subtype)

lemma gram_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    (Φ : F K d →ₗ[K] F K d →ₗ[K] K) (i j : ι) : gram b Φ i j = Φ (b i) (b j) := by
  rw [gram, LinearMap.BilinForm.toMatrix_apply]
  rfl

lemma gram_pull {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (a : Module.End K (deg K d m))
    (h : ∀ u v : deg K d m, Ψ (a u) (a v) = Φ u v) :
    gram b Φ = (LinearMap.toMatrix b b a).transpose * gram b Ψ * LinearMap.toMatrix b b a := by
  rw [gram, gram, ← LinearMap.BilinForm.toMatrix_comp b b]
  congr 1
  exact LinearMap.ext fun u => LinearMap.ext fun v => (h u v).symm

/-- An isometry `a` of the middle forms changes the Gram determinant by `(det a)²`. -/
lemma det_gram_pull {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (a : Module.End K (deg K d m))
    (h : ∀ u v : deg K d m, Ψ (a u) (a v) = Φ u v) :
    (gram b Φ).det = LinearMap.det a ^ 2 * (gram b Ψ).det := by
  rw [gram_pull b a h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

/-- The class of the Gram determinant modulo `2k`-th powers is an isometry invariant. -/
theorem det_gram_invariant [CharZero K] (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∃ k : ℕ, k * d = m * finrank K (deg K d m) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
        {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h1 : IsDegForm m Φ) (_ : MidNondeg m Φ)
        (h2 : IsDegForm m Ψ),
        (∃ f : N h1 ≃ₗ⁅K⁆ N h2, ∀ y z, form h2 (f y) (f z) = form h1 y z) →
          ∃ c : K, c ≠ 0 ∧ (gram b Φ).det = c ^ (2 * k) * (gram b Ψ).det := by
  obtain ⟨k, hk, hdet⟩ := det_rho (K := K) (by omega : 0 < d) m
  refine ⟨k, hk, fun b Φ Ψ h1 n1 h2 h => ?_⟩
  obtain ⟨g, hg⟩ := (isometric_iff hd hm h1 n1 h2).1 h
  have g0 : LinearMap.det g.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' g).ne_zero
  refine ⟨LinearMap.det g.toLinearMap, g0, ?_⟩
  rw [det_gram_pull b (rho m g.toLinearMap) (fun u v => hg u v), hdet _ g0, ← pow_mul,
    mul_comm k]

end MaximalQuadratic

end
