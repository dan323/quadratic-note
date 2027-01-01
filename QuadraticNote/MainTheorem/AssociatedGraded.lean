import QuadraticNote.MainTheorem.DegreeForm

/-!
# Part (c): the associated graded algebra

If `n` is quadratic of maximal dimension, then the leading part `Φ` of its form, pulled back to the
free algebra, is of degree `2m` and nondegenerate in the middle, and the associated graded of the
lower central series of `n` is `N Φ` (`associated_graded`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-! ### Projections onto the degrees -/

/-- `D` applied to the part of length `n`. -/
def Dpart (n : ℕ) : T K d →ₗ[K] F K d :=
  Finsupp.linearCombination K
      (fun w : FreeMonoid (Fin d) => if w.toList.length = n then word w.toList else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The component of degree `n`. -/
def pr (n : ℕ) : F K d →ₗ[K] F K d := (n : K)⁻¹ • (Dpart n ∘ₗ (α (K := K) (d := d)).toLinearMap)

/-- `pr n` vanishes on the other degrees. -/
lemma pr_of_mem_ne {n k : ℕ} (h : n ≠ k) {u : F K d} (hu : u ∈ deg K d k) : pr n u = 0 := by
  have : Dpart n (α u) = 0 := by
    rw [Dpart, LinearMap.comp_apply, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    dsimp only
    rw [ite_eq_right, smul_zero]
    intro hl
    exact Finsupp.mem_support_iff.1 hw (α_homogeneous hu w.toList (by omega))
  simp [pr, this]

/-- `pr n` is the identity on degree `n`. -/
lemma pr_of_mem [CharZero K] {n : ℕ} (hn : 1 ≤ n) {u : F K d} (hu : u ∈ deg K d n) :
    pr n u = u := by
  have h : Dpart n (α u) = D (α u) := by
    rw [Dpart, D, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun w hw => ?_
    rw [ite_eq_left]
    by_contra hl
    exact Finsupp.mem_support_iff.1 hw (α_homogeneous hu w.toList hl)
  have h2 : pr n u = (n : K)⁻¹ • Dpart n (α u) := rfl
  rw [h2, h, D_α hn hu, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]

/-! ### The leading part of a form -/

variable {m : ℕ} {L : Type*} [LieRing L] [LieAlgebra K L]

/-- The part of total degree `2m` of the pull back of `B`. -/
def leading (m : ℕ) (B : L →ₗ[K] L →ₗ[K] K) (π : F K d →ₗ⁅K⁆ L) : F K d →ₗ[K] F K d →ₗ[K] K :=
  ∑ i ∈ Finset.Icc 1 (2 * m - 1),
    B.compl₁₂ (π.toLinearMap ∘ₗ pr i) (π.toLinearMap ∘ₗ pr (2 * m - i))

lemma leading_apply (B : L →ₗ[K] L →ₗ[K] K) (π : F K d →ₗ⁅K⁆ L) (u v : F K d) :
    leading m B π u v =
      ∑ i ∈ Finset.Icc 1 (2 * m - 1), B (π (pr i u)) (π (pr (2 * m - i) v)) := by
  simp [leading, LinearMap.sum_apply]

variable [CharZero K] (B : L →ₗ[K] L →ₗ[K] K) (π : F K d →ₗ⁅K⁆ L)

lemma leading_of_mem {a b : ℕ} {u v : F K d} (hu : u ∈ deg K d a) (hv : v ∈ deg K d b) :
    leading m B π u v = if a + b = 2 * m then B (π u) (π v) else 0 := by
  rw [leading_apply]
  split_ifs with hab
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [deg_zero, Submodule.mem_bot] at hv
      simp [hv]
    rw [Finset.sum_eq_single a]
    · rw [pr_of_mem ha hu, show 2 * m - a = b by omega, pr_of_mem hb hv]
    · intro i _ hi
      simp [pr_of_mem_ne hi hu]
    · intro h
      rw [Finset.mem_Icc] at h
      omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    by_cases h1 : i = a
    · have h2 : 2 * m - i ≠ b := by omega
      simp [pr_of_mem_ne h2 hv]
    · simp [pr_of_mem_ne h1 hu]

/-- The leading part of a quadratic form is a form of degree `2m`. -/
lemma isDegForm_leading (hB : IsQuadratic B) : IsDegForm m (leading m B π) where
  symm u v := by
    refine free_induction (P := fun u => leading m B π u v = leading m B π v u) (by simp)
      (fun a b ha hb => by simp [ha, hb]) (fun a u hu => ?_) u
    refine free_induction (P := fun v => leading m B π u v = leading m B π v u) (by simp)
      (fun a b ha hb => by simp [ha, hb]) (fun b v hv => ?_) v
    rw [leading_of_mem B π hu hv, leading_of_mem B π hv hu, add_comm b a, hB.symm]
  invariant u v w := by
    refine free_induction (P := fun u => leading m B π ⁅u, v⁆ w = leading m B π u ⁅v, w⁆)
      (by simp) (fun a b ha hb => by simp [add_lie, ha, hb]) (fun a u hu => ?_) u
    refine free_induction (P := fun v => leading m B π ⁅u, v⁆ w = leading m B π u ⁅v, w⁆)
      (by simp) (fun a b ha hb => by simp [add_lie, lie_add, ha, hb]) (fun b v hv => ?_) v
    refine free_induction (P := fun w => leading m B π ⁅u, v⁆ w = leading m B π u ⁅v, w⁆)
      (by simp) (fun a b ha hb => by simp [lie_add, ha, hb]) (fun c w hw => ?_) w
    rw [leading_of_mem B π (lie_mem hu hv) hw, leading_of_mem B π hu (lie_mem hv hw),
      LieHom.map_lie, LieHom.map_lie, hB.invariant, add_assoc]
  degree hu hv hab := by rw [leading_of_mem B π hu hv, ite_eq_right hab]

/-! ### The theorem -/

omit [CharZero K] in
/-- `C^i` and `C^j` are orthogonal when `C^{2m} = 0` and `i + j ≥ 2m + 1`. -/
lemma orthogonal_of_lcs {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (h : lowerCentralSeries K L L (2 * m - 1) = ⊥) {i j : ℕ} (hij : 2 * m - 1 ≤ i + j) {a b : L}
    (ha : a ∈ lowerCentralSeries K L L i) (hb : b ∈ lowerCentralSeries K L L j) : B a b = 0 := by
  refine lcs_orth_ucs hB i a ha b (lcs_le_ucs j i ?_ hb)
  exact le_bot_iff.1 (h ▸ antitone_lowerCentralSeries K L L (by omega))

/-- **(c)** The associated graded of an algebra of maximal dimension is `n(Φ)` for the leading
part `Φ` of its form. -/
theorem associated_graded [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (h : lowerCentralSeries K L L (2 * m - 1) = ⊥)
    (hfin : finrank K L = ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i)) :
    ∃ (Φ : F K d →ₗ[K] F K d →ₗ[K] K) (hΦ : IsDegForm m Φ), MidNondeg m Φ ∧
      (∀ a b : ℕ, a + b = 2 * m → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ u v = B (π u) (π v)) ∧
      (∀ i, 1 ≤ i → ∀ u ∈ deg K d i, π u ∈ lowerCentralSeries K L L (i - 1) ∧
        (π u ∈ lowerCentralSeries K L L i ↔ mk hΦ u = 0)) ∧
      (∀ i, 1 ≤ i → ∀ y ∈ lowerCentralSeries K L L (i - 1),
        ∃ u ∈ deg K d i, y - π u ∈ lowerCentralSeries K L L i) := by
  have hΦ := isDegForm_leading (m := m) B π hB
  set Φ := leading m B π with hΦdef
  -- equality in the bound
  have q1 := finrank_quotient_lcs_le π hπ (m - 1)
  have q2 := finrank_quotient_lcs_le π hπ m
  have q3 := finrank_le_quotients hB m hm h
  have e1 : finrank K (L ⧸ (lowerCentralSeries K L L (m - 1)).toSubmodule) =
      ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) := by omega
  have e2 : finrank K (L ⧸ (lowerCentralSeries K L L m).toSubmodule) =
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i) := by omega
  have ginj : Function.Injective (gmap π m) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
      (gmap_surjective π hπ m)
    rw [finrank_pi_fintype, e2, Finset.sum_coe_sort (Finset.Icc 1 m)
      fun i => finrank K (deg K d i)]
  -- up to the middle degree there are no relations
  have low : ∀ i, 1 ≤ i → i ≤ m → ∀ u ∈ deg K d i, π u ∈ lowerCentralSeries K L L i → u = 0 := by
    intro i hi him u hu hmem
    have rep : ∀ w ∈ ⨆ n, ⨆ (_ : i < n), deg K d n,
        ∃ f : (k : Finset.Icc 1 m) → deg K d k, (∀ k : Finset.Icc 1 m, (k : ℕ) ≤ i → f k = 0) ∧
          (lowerCentralSeries K L L m).toSubmodule.mkQ (π w) = gmap π m f := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem n w hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hin w hw =>
          by_cases hnm : n ≤ m
          · have hn : n ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hnm⟩
            refine ⟨_, fun k hk => ?_, (gmap_single π m n hn ⟨w, hw⟩).symm⟩
            have : k ≠ ⟨n, hn⟩ := by rintro rfl; simp at hk; omega
            rw [Pi.single_eq_of_ne this]
          · refine ⟨0, fun _ _ => rfl, ?_⟩
            rw [map_zero]
            exact (Submodule.Quotient.mk_eq_zero _).2
              (antitone_lowerCentralSeries K L L (by omega) (map_mem_lcs π hw))
        | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨f, hf, ef⟩ := ha
          obtain ⟨g, hg, eg⟩ := hb
          exact ⟨f + g, fun k hk => by simp [hf k hk, hg k hk], by rw [map_add, map_add, map_add, ef, eg]⟩
      | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨f, hf, ef⟩ := ha
        obtain ⟨g, hg, eg⟩ := hb
        exact ⟨f + g, fun k hk => by simp [hf k hk, hg k hk], by rw [map_add, map_add, map_add, ef, eg]⟩
    obtain ⟨w, hw, hwu⟩ := lcs_le_map π hπ i hmem
    obtain ⟨f, hf, ef⟩ := rep w hw
    have hi' : i ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hi, him⟩
    have heq : gmap π m (Pi.single (M := fun k : Finset.Icc 1 m => deg K d k) ⟨i, hi'⟩ ⟨u, hu⟩) =
        gmap π m f := by
      rw [gmap_single, ← ef, show π w = π u from hwu]
    have := congrFun (ginj heq) ⟨i, hi'⟩
    rw [Pi.single_eq_same, hf ⟨i, hi'⟩ le_rfl] at this
    exact congrArg Subtype.val this
  have span : ∀ i, 1 ≤ i → ∀ y ∈ lowerCentralSeries K L L (i - 1),
      ∃ u ∈ deg K d i, y - π u ∈ lowerCentralSeries K L L i := by
    intro i hi y hy
    obtain ⟨w, hw, rfl⟩ := lcs_le_map π hπ (i - 1) hy
    have : ∀ w ∈ ⨆ n, ⨆ (_ : i - 1 < n), deg K d n,
        ∃ u ∈ deg K d i, π w - π u ∈ lowerCentralSeries K L L i := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem n w hw =>
        induction hw using Submodule.iSup_induction' with
        | mem hin z hz =>
          by_cases hne : n = i
          · exact ⟨z, hne ▸ hz, by simp⟩
          · refine ⟨0, zero_mem _, ?_⟩
            rw [map_zero, sub_zero]
            exact antitone_lowerCentralSeries K L L (by omega) (map_mem_lcs π hz)
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨p, hp, ep⟩ := ha
          obtain ⟨q, hq, eq⟩ := hb
          exact ⟨p + q, add_mem hp hq, by
            rw [map_add, map_add, add_sub_add_comm]; exact add_mem ep eq⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨p, hp, ep⟩ := ha
        obtain ⟨q, hq, eq⟩ := hb
        exact ⟨p + q, add_mem hp hq, by
          rw [map_add, map_add, add_sub_add_comm]; exact add_mem ep eq⟩
    exact this w hw
  have lead : ∀ a b : ℕ, a + b = 2 * m → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      Φ u v = B (π u) (π v) := fun a b hab u hu v hv => by
    rw [hΦdef, leading_of_mem B π hu hv, ite_eq_left hab]
  have mid : MidNondeg m Φ := by
    intro u hu h0
    refine low m hm le_rfl u hu ?_
    have horth : π u ∈ (⊥ : LieSubmodule K L L).ucs (m - 1) := by
      refine mem_ucs_of_orthogonal hB (m - 1) _ fun z hz => ?_
      obtain ⟨v, hv, hzv⟩ := span m hm z hz
      have h1 : B (π v) (π u) = 0 := by
        rw [hB.symm, ← lead m m (by omega) u hu v hv]
        exact h0 v hv
      have h2 : B (z - π v) (π u) = 0 :=
        orthogonal_of_lcs hB h (i := m) (j := m - 1) (by omega) hzv (map_mem_lcs π hu)
      rwa [map_sub, LinearMap.sub_apply, h1, sub_zero] at h2
    -- `C^{m+1} = Z_{m-1}`, by dimension
    have hle : (lowerCentralSeries K L L m).toSubmodule ≤
        ((⊥ : LieSubmodule K L L).ucs (m - 1)).toSubmodule :=
      lcs_le_ucs m (m - 1) (by rwa [show m + (m - 1) = 2 * m - 1 by omega])
    have hZ : ((⊥ : LieSubmodule K L L).ucs (m - 1)).toSubmodule ≤
        LinearMap.BilinForm.orthogonal B (lowerCentralSeries K L L (m - 1)).toSubmodule := by
      intro y hy z hz
      exact lcs_orth_ucs hB (m - 1) z hz y hy
    have hrefl : LinearMap.BilinForm.IsRefl B := fun a b hab => by rw [hB.symm]; exact hab
    have hnd : LinearMap.BilinForm.Nondegenerate B :=
      ⟨fun a ha => hB.nondegenerate a ha,
        fun a ha => hB.nondegenerate a fun y => by rw [hB.symm]; exact ha y⟩
    have hdim := LinearMap.BilinForm.finrank_orthogonal hnd
      (lowerCentralSeries K L L (m - 1)).toSubmodule
    have h3 := Submodule.finrank_quotient_add_finrank
      (lowerCentralSeries K L L (m - 1)).toSubmodule
    have h4 := Submodule.finrank_quotient_add_finrank (lowerCentralSeries K L L m).toSubmodule
    have h5 := Submodule.finrank_mono hZ
    have : (lowerCentralSeries K L L m).toSubmodule =
        ((⊥ : LieSubmodule K L L).ucs (m - 1)).toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hle (by
        have key : finrank K ((⊥ : LieSubmodule K L L).ucs (m - 1)).toSubmodule ≤
            finrank K (lowerCentralSeries K L L m).toSubmodule := by
          refine h5.trans (le_of_eq ?_)
          have hL : finrank K L =
              finrank K (L ⧸ (lowerCentralSeries K L L (m - 1)).toSubmodule) +
              finrank K (L ⧸ (lowerCentralSeries K L L m).toSubmodule) := by
            rw [e1, e2, hfin]
          rw [hdim]
          omega
        exact key)
    change π u ∈ (lowerCentralSeries K L L m).toSubmodule
    rw [this]
    exact horth
  -- relations of the associated graded
  have fwd : ∀ i, 1 ≤ i → ∀ u ∈ deg K d i, π u ∈ lowerCentralSeries K L L i → mk hΦ u = 0 := by
    intro i hi u hu hmem
    rw [mk_eq_zero]
    refine eq_zero_of_forall hΦ hu fun v hv => ?_
    by_cases h2 : i ≤ 2 * m - 1
    · rw [lead i (2 * m - i) (by omega) u hu v hv]
      exact orthogonal_of_lcs hB h (i := i) (j := 2 * m - i - 1) (by omega) hmem
        (map_mem_lcs π hv)
    · rw [show 2 * m - i = 0 by omega, deg_zero, Submodule.mem_bot] at hv
      simp [hv]
  -- and there are no others, by counting
  let r : (i : ℕ) → deg K d i →ₗ[K] L ⧸ (lowerCentralSeries K L L i).toSubmodule :=
    fun i => (lowerCentralSeries K L L i).toSubmodule.mkQ ∘ₗ π.toLinearMap ∘ₗ (deg K d i).subtype
  have kerle : ∀ i, 1 ≤ i → LinearMap.ker (r i) ≤ LinearMap.ker (pairing m Φ i) := by
    intro i hi u hu
    have := fwd i hi u u.2 ((Submodule.Quotient.mk_eq_zero _).1 hu)
    rw [mk_eq_zero] at this
    exact LinearMap.ext fun v => this v
  have rank_le : ∀ i, 1 ≤ i →
      finrank K (LinearMap.range (r i)) + finrank K (lowerCentralSeries K L L i).toSubmodule ≤
        finrank K (lowerCentralSeries K L L (i - 1)).toSubmodule := by
    intro i hi
    set S := (lowerCentralSeries K L L (i - 1)).toSubmodule with hS
    set C := (lowerCentralSeries K L L i).toSubmodule with hC
    have hCS : C ≤ S := antitone_lowerCentralSeries K L L (by omega)
    have h1 : LinearMap.range (r i) ≤ LinearMap.range (C.mkQ ∘ₗ S.subtype) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨π u, map_mem_lcs π u.2⟩, rfl⟩
    have h2 := (C.mkQ ∘ₗ S.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.ker_comp, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hCS).finrank_eq] at h2
    have h3 := Submodule.finrank_mono h1
    exact (Nat.add_le_add_right h3 _).trans h2.le
  have tele : ∀ k, ∑ i ∈ Finset.Icc 1 k, finrank K (LinearMap.range (r i)) +
      finrank K (lowerCentralSeries K L L k).toSubmodule ≤ finrank K L := by
    intro k
    induction k with
    | zero => simpa using Submodule.finrank_le (lowerCentralSeries K L L 0).toSubmodule
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := rank_le (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      omega
  have total_pairing : ∑ i ∈ Finset.Icc 1 (2 * m - 1),
      finrank K (LinearMap.range (pairing m Φ i)) = finrank K L := by
    rw [hfin, ← sum_reflect (fun i => finrank K (deg K d i)) m hm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    exact finrank_range_pairing hΦ mid hd hi.1 hi.2
  have termle : ∀ i ∈ Finset.Icc 1 (2 * m - 1),
      finrank K (LinearMap.range (pairing m Φ i)) ≤ finrank K (LinearMap.range (r i)) := by
    intro i hi
    have h1 := (pairing m Φ i).finrank_range_add_finrank_ker
    have h2 := (r i).finrank_range_add_finrank_ker
    have h3 := Submodule.finrank_mono (kerle i (Finset.mem_Icc.1 hi).1)
    omega
  have termeq : ∀ i ∈ Finset.Icc 1 (2 * m - 1),
      finrank K (LinearMap.range (pairing m Φ i)) = finrank K (LinearMap.range (r i)) := by
    refine (Finset.sum_eq_sum_iff_of_le termle).1 (le_antisymm (Finset.sum_le_sum termle) ?_)
    have := tele (2 * m - 1)
    omega
  refine ⟨Φ, hΦ, mid, lead, fun i hi u hu => ⟨map_mem_lcs π hu, fwd i hi u hu, fun h0 => ?_⟩, span⟩
  by_cases h2 : i ≤ 2 * m - 1
  swap
  · have : lowerCentralSeries K L L (i - 1) = ⊥ :=
      le_bot_iff.1 (h ▸ antitone_lowerCentralSeries K L L (by omega))
    have h3 := map_mem_lcs π hu
    rw [this, LieSubmodule.mem_bot] at h3
    rw [h3]
    exact zero_mem _
  have hker : LinearMap.ker (r i) = LinearMap.ker (pairing m Φ i) := by
    refine Submodule.eq_of_le_of_finrank_le (kerle i hi) ?_
    have h1 := (pairing m Φ i).finrank_range_add_finrank_ker
    have h3 := (r i).finrank_range_add_finrank_ker
    have h4 := termeq i (Finset.mem_Icc.2 ⟨hi, h2⟩)
    omega
  have : (⟨u, hu⟩ : deg K d i) ∈ LinearMap.ker (pairing m Φ i) := by
    rw [mk_eq_zero] at h0
    exact LinearMap.ext fun v => h0 v
  rw [← hker] at this
  exact (Submodule.Quotient.mk_eq_zero _).1 this

end MaximalQuadratic

end
