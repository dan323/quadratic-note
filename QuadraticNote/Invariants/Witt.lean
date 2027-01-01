import QuadraticNote.MainTheorem.AssociatedGraded
import QuadraticNote.MainTheorem.Isometry

/-!
# The underlying quadratic space

A quadratic algebra of maximal dimension, graded or not, is the orthogonal sum of its middle form
and hyperbolic planes (`witt_decomposition`), and the middle form is that of a graded algebra
(`leading_equivalent`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### Linear algebra: splitting off a totally isotropic subspace -/

/-- If `f` embeds a nondegenerate space in `V`, and `S` is a totally isotropic subspace of
dimension `n`, orthogonal to the image of `f`, with `dim V = dim M + 2n`, then `V` is `M` plus `n`
hyperbolic planes. -/
theorem exists_hyperbolic_decomposition [CharZero K] {V M : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (B : V →ₗ[K] V →ₗ[K] K) (hsymm : ∀ x y, B x y = B y x) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (f : M →ₗ[K] V) (hf : ∀ u, (∀ v, B (f u) (f v) = 0) → u = 0)
    (S : Submodule K V) (n : ℕ) (hS : finrank K S = n) (hiso : ∀ x ∈ S, ∀ y ∈ S, B x y = 0)
    (horth : ∀ x ∈ S, ∀ u, B x (f u) = 0) (hdim : finrank K V = finrank K M + 2 * n) :
    ∃ e : V ≃ₗ[K] M × (Fin n → K) × (Fin n → K), ∀ a b,
      B a b = B (f (e a).1) (f (e b).1) +
        ∑ i, ((e a).2.1 i * (e b).2.2 i + (e a).2.2 i * (e b).2.1 i) := by
  have hrefl : LinearMap.BilinForm.IsRefl B := fun a b hab => by rw [hsymm]; exact hab
  have hnd : LinearMap.BilinForm.Nondegenerate B :=
    ⟨hB, fun a ha => hB a fun y => by rw [hsymm]; exact ha y⟩
  let s : Basis (Fin n) K S := Module.finBasisOfFinrankEq K S hS
  set W := LinearMap.BilinForm.orthogonal B (LinearMap.range f) with hW
  have memW : ∀ w, w ∈ W ↔ ∀ u, B (f u) w = 0 := by
    intro w
    constructor
    · exact fun h u => h (f u) ⟨u, rfl⟩
    · rintro h _ ⟨u, rfl⟩
      exact h u
  -- `W` surjects onto the dual of `S`
  let φ : W →ₗ[K] (Fin n → K) := LinearMap.pi fun i => (B (s i : V)).domRestrict W
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra htop
    obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
    apply hl0
    set c : Fin n → K := fun i => l (Pi.single i 1) with hc
    have hlc : ∀ y : Fin n → K, l y = ∑ i, y i * c i := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [map_sum, hc]
    set z : V := ∑ i, c i • (s i : V) with hz
    have hzS : z ∈ S := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (s i).2
    have hzW : z ∈ LinearMap.BilinForm.orthogonal B W := by
      intro w hw
      have : l (φ ⟨w, hw⟩) = 0 := hl ⟨⟨w, hw⟩, rfl⟩
      rw [hlc] at this
      change B w z = 0
      rw [hsymm, hz]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hW, LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl] at hzW
    obtain ⟨u, hu⟩ := hzW
    have hu0 : u = 0 := hf u fun v => by rw [hu]; exact horth z hzS v
    have hz0 : (∑ i, c i • s i : S) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      rw [← hz, ← hu, hu0, map_zero]
    have hc0 := Fintype.linearIndependent_iff.1 s.linearIndependent c hz0
    exact LinearMap.ext fun y => by simp [hlc, hc0]
  obtain ⟨σ, hσ⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  let p : Fin n → V := fun j => (σ (Pi.single j 1) : V)
  have hpW : ∀ j u, B (f u) (p j) = 0 := fun j => (memW _).1 (σ (Pi.single j 1)).2
  have hsp : ∀ i j, B (s i) (p j) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (LinearMap.congr_fun hσ (Pi.single j 1)) i
    simpa [φ, p, Pi.single_apply] using this
  -- correct `p` to span a totally isotropic space
  let q : Fin n → V := fun j => p j - (2 : K)⁻¹ • ∑ k, B (p j) (p k) • (s k : V)
  have hsq : ∀ i j, B (s i) (q j) = if i = j then 1 else 0 := by
    intro i j
    have : ∑ k, B (p j) (p k) * B (s i) (s k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hiso _ (s i).2 _ (s k).2, mul_zero]
    simp only [q, map_sub, map_smul, map_sum, smul_eq_mul, this, mul_zero, sub_zero, hsp]
  have hpq : ∀ i j, B (p i) (q j) = (2 : K)⁻¹ * B (p i) (p j) := by
    intro i j
    have : ∑ k, B (p j) (p k) * B (p i) (s k) = B (p j) (p i) := by
      rw [Finset.sum_eq_single i]
      · rw [hsymm (p i) (s i), hsp, ite_eq_left rfl, mul_one]
      · intro k _ hk
        rw [hsymm (p i) (s k), hsp, ite_eq_right hk, mul_zero]
      · simp
    simp only [q, map_sub, map_smul, map_sum, smul_eq_mul, this]
    rw [hsymm (p j) (p i)]
    field_simp
    ring
  have hqq : ∀ i j, B (q i) (q j) = 0 := by
    intro i j
    have h1 : B (q i) (q j) =
        B (p i) (q j) - (2 : K)⁻¹ * ∑ k, B (p i) (p k) * B (s k) (q j) := by
      conv_lhs => rw [show q i = p i - (2 : K)⁻¹ • ∑ k, B (p i) (p k) • (s k : V) from rfl]
      simp only [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul]
    rw [h1, hpq]
    simp [hsq]
  have hfq : ∀ u j, B (f u) (q j) = 0 := by
    intro u j
    have : ∑ k, B (p j) (p k) * B (f u) (s k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hsymm (f u), horth _ (s k).2, mul_zero]
    simp only [q, map_sub, map_smul, map_sum, smul_eq_mul, this, mul_zero, sub_zero, hpW]
  have hfs : ∀ u j, B (f u) (s j) = 0 := fun u j => by rw [hsymm]; exact horth _ (s j).2 u
  let g : M × (Fin n → K) × (Fin n → K) →ₗ[K] V :=
    f.coprod ((Fintype.linearCombination K fun i => (s i : V)).coprod
      (Fintype.linearCombination K q))
  have hg : ∀ x, g x = f x.1 + (∑ i, x.2.1 i • (s i : V) + ∑ i, x.2.2 i • q i) := fun x => by
    simp [g, Fintype.linearCombination_apply]
  have key : ∀ x y, B (g x) (g y) = B (f x.1) (f y.1) +
      ∑ i, (x.2.1 i * y.2.2 i + x.2.2 i * y.2.1 i) := by
    intro x y
    have a1 : ∀ u (c : Fin n → K), B (f u) (∑ i, c i • (s i : V)) = 0 := fun u c => by
      simp [hfs]
    have a2 : ∀ u (c : Fin n → K), B (f u) (∑ i, c i • q i) = 0 := fun u c => by
      simp [hfq]
    have a3 : ∀ c c' : Fin n → K, B (∑ i, c i • (s i : V)) (∑ i, c' i • (s i : V)) = 0 :=
      fun c c' => hiso _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (s i).2) _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (s i).2)
    have a4 : ∀ c c' : Fin n → K, B (∑ i, c i • q i) (∑ i, c' i • q i) = 0 := fun c c' => by
      simp [hqq]
    have a5 : ∀ c c' : Fin n → K, B (∑ i, c i • (s i : V)) (∑ i, c' i • q i) = ∑ i, c i * c' i := by
      intro c c'
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hsq,
        mul_ite, mul_one, mul_zero]
      simp [mul_comm]
    have a1' : ∀ u (c : Fin n → K), B (∑ i, c i • (s i : V)) (f u) = 0 := fun u c => by
      rw [hsymm]; exact a1 u c
    have a2' : ∀ u (c : Fin n → K), B (∑ i, c i • q i) (f u) = 0 := fun u c => by
      rw [hsymm]; exact a2 u c
    have a5' : ∀ c c' : Fin n → K, B (∑ i, c i • q i) (∑ i, c' i • (s i : V)) = ∑ i, c i * c' i :=
      fun c c' => by
        rw [hsymm, a5]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hg, hg]
    simp only [map_add, LinearMap.add_apply, a1, a2, a1', a2', a3, a4, a5, a5', add_zero, zero_add,
      Finset.sum_add_distrib]
    ring
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : ∀ y : M × (Fin n → K) × (Fin n → K),
        B (f x.1) (f y.1) + ∑ i, (x.2.1 i * y.2.2 i + x.2.2 i * y.2.1 i) = 0 := by
      intro y
      rw [← key, LinearMap.mem_ker.1 hx, map_zero, LinearMap.zero_apply]
    have h1 : x.1 = 0 := hf _ fun v => by simpa using h0 (v, 0, 0)
    have h2 : x.2.1 = 0 := funext fun i => by
      simpa [Pi.single_apply, h1] using h0 (0, 0, Pi.single i 1)
    have h3 : x.2.2 = 0 := funext fun i => by
      simpa [Pi.single_apply, h1] using h0 (0, Pi.single i 1, 0)
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hfin : finrank K (M × (Fin n → K) × (Fin n → K)) = finrank K V := by
    rw [finrank_prod, finrank_prod, finrank_fin_fun, hdim]
    omega
  let e := LinearEquiv.ofInjectiveOfFinrankEq g ginj hfin
  refine ⟨e.symm, fun a b => ?_⟩
  have : ∀ a, g (e.symm a) = a := fun a => e.apply_symm_apply a
  conv_lhs => rw [← this a, ← this b]
  exact key _ _

/-! ### Theorem: the underlying quadratic space -/

variable {d m : ℕ} {L : Type*} [LieRing L] [LieAlgebra K L]

/-- A quadratic algebra of maximal dimension is its middle form plus hyperbolic planes. -/
theorem witt_decomposition [CharZero K] [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K}
    (hB : IsQuadratic B) (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (hd : 2 ≤ d)
    (hm : 1 ≤ m) (h : lowerCentralSeries K L L (2 * m - 1) = ⊥)
    (hfin : finrank K L = ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i)) :
    ∃ (Φ : F K d →ₗ[K] F K d →ₗ[K] K) (_ : IsDegForm m Φ), MidNondeg m Φ ∧
      (∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = B (π u) (π v)) ∧
      ∃ e : L ≃ₗ[K] deg K d m × (Fin (∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i)) → K) ×
          (Fin (∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i)) → K),
        ∀ a b, B a b = Φ (e a).1 (e b).1 +
          ∑ i, ((e a).2.1 i * (e b).2.2 i + (e a).2.2 i * (e b).2.1 i) := by
  obtain ⟨Φ, hΦ, mid, lead, -, -⟩ := associated_graded hB π hπ hd hm h hfin
  have leadm : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = B (π u) (π v) :=
    fun u hu v hv => lead m m (by omega) u hu v hv
  refine ⟨Φ, hΦ, mid, leadm, ?_⟩
  set n := ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) with hn
  have hsum : ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i) = n + finrank K (deg K d m) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), hn, Nat.add_sub_cancel]
  set S := (lowerCentralSeries K L L m).toSubmodule with hSdef
  have hS : finrank K S = n := by
    have h1 := finrank_le_quotients hB m hm h
    have h2 := finrank_quotient_lcs_le π hπ (m - 1)
    have h3 := finrank_quotient_lcs_le π hπ m
    have h4 := Submodule.finrank_quotient_add_finrank S
    rw [← hSdef] at h1 h3
    omega
  let f : deg K d m →ₗ[K] L := π.toLinearMap ∘ₗ (deg K d m).subtype
  obtain ⟨e, he⟩ := exists_hyperbolic_decomposition B hB.symm hB.nondegenerate f
    (fun u hu => Subtype.ext (mid _ u.2 fun v hv => by
      rw [leadm _ u.2 v hv]; exact hu ⟨v, hv⟩))
    S n hS
    (fun x hx y hy => orthogonal_of_lcs hB h (i := m) (j := m) (by omega) hx hy)
    (fun x hx u => orthogonal_of_lcs hB h (i := m) (j := m - 1) (by omega) hx
      (map_mem_lcs π u.2))
    (by omega)
  refine ⟨e, fun a b => ?_⟩
  rw [he, leadm _ (e a).1.2 _ (e b).1.2]
  rfl

/-! ### The leading form is an isometry invariant -/

/-- Isometric algebras of maximal dimension have equivalent leading forms. -/
theorem leading_equivalent [CharZero K] {L' : Type*} [LieRing L'] [LieAlgebra K L']
    {B : L →ₗ[K] L →ₗ[K] K} {B' : L' →ₗ[K] L' →ₗ[K] K} (hB' : IsQuadratic B')
    (π : F K d →ₗ⁅K⁆ L) (π' : F K d →ₗ⁅K⁆ L') (hπ' : Function.Surjective π')
    (hd : 2 ≤ d) (hm : 1 ≤ m) (h' : lowerCentralSeries K L' L' (2 * m - 1) = ⊥)
    {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h1 : IsDegForm m Φ) (n1 : MidNondeg m Φ)
    (h2 : IsDegForm m Ψ)
    (lead : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = B (π u) (π v))
    (lead' : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Ψ u v = B' (π' u) (π' v))
    (f : L ≃ₗ⁅K⁆ L') (hf : ∀ a b, B' (f a) (f b) = B a b) :
    ∃ g : (Fin d → K) ≃ₗ[K] (Fin d → K),
      ∀ u v, Ψ (lin g.toLinearMap u) (lin g.toLinearMap v) = Φ u v := by
  let ρ : F K d →ₗ⁅K⁆ L' := (f : L →ₗ⁅K⁆ L').comp π
  have lift : ∀ i : Fin d, ∃ a : Fin d → K,
      ρ (gen K i) - π' (vec a) ∈ lowerCentralSeries K L' L' 1 := by
    intro i
    obtain ⟨w, hw⟩ := hπ' (ρ (gen K i))
    obtain ⟨a, ha⟩ := exists_vec w
    refine ⟨a, ?_⟩
    rw [← hw, ← map_sub]
    refine ge_induction (P := fun z => π' z ∈ lowerCentralSeries K L' L' 1) (by simp)
      (fun p q hp hq => by rw [map_add]; exact add_mem hp hq) (fun n hn u hu => ?_) ha
    exact antitone_lowerCentralSeries K L' L' (by omega) (map_mem_lcs π' hu)
  choose c hc using lift
  set g : (Fin d → K) →ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).constr K c with hg
  have gx : ∀ i : Fin d, lin g (gen K i) = vec (c i) := by
    intro i
    have : g (Pi.single i 1) = c i := by
      rw [hg, ← Pi.basisFun_apply, Basis.constr_basis]
    rw [lin_x, this]
  -- `f ∘ π` agrees with `π' ∘ g` to leading order
  have approx : ∀ l : List (Fin d), l ≠ [] →
      ρ (wrd K l) - π' (lin g (wrd K l)) ∈ lowerCentralSeries K L' L' l.length := by
    refine pos_induction
      (P := fun n u => ρ u - π' (lin g u) ∈ lowerCentralSeries K L' L' n) (fun i => ?_) ?_
    · rw [gx]; exact hc i
    · intro i n u hn hu ih
      have e1 : ρ ⁅gen K i, u⁆ - π' (lin g ⁅gen K i, u⁆) =
          ⁅ρ (gen K i), ρ u - π' (lin g u)⁆ +
            ⁅ρ (gen K i) - π' (vec (c i)), π' (lin g u)⁆ := by
        simp only [LieHom.map_lie, gx, lie_sub, sub_lie]
        abel
      rw [e1]
      refine add_mem ?_ ?_
      · rw [lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih
      · have hz : π' (lin g u) ∈ lowerCentralSeries K L' L' (n - 1) :=
          map_mem_lcs π' (lin_mem g hu)
        rw [← lie_skew]
        refine neg_mem ?_
        have key : ∀ a ∈ lowerCentralSeries K L' L' (n - 1), ∀ b ∈ lowerCentralSeries K L' L' 1,
            ⁅a, b⁆ ∈ lowerCentralSeries K L' L' (n + 1) := by
          intro a ha b hb
          have : ∀ b ∈ lowerCentralSeries K L' L' 1, ∀ a ∈ lowerCentralSeries K L' L' (n - 1),
              ⁅b, a⁆ ∈ lowerCentralSeries K L' L' (n + 1) := by
            intro b hb a ha
            obtain ⟨p, hp, rfl⟩ := lcs_le_map π' hπ' 1 hb
            obtain ⟨q, hq, rfl⟩ := lcs_le_map π' hπ' (n - 1) ha
            change π' p ∈ _ at *
            change ⁅π' p, π' q⁆ ∈ _
            rw [← LieHom.map_lie]
            have pg : p ∈ ge K d 2 :=
              (iSup₂_le fun k hk _ hx => mem_ge (by omega) hx :
                (⨆ k, ⨆ (_ : 1 < k), deg K d k) ≤ ge K d 2) hp
            have qg : q ∈ ge K d n :=
              (iSup₂_le fun k hk _ hx => mem_ge (by omega) hx :
                (⨆ k, ⨆ (_ : n - 1 < k), deg K d k) ≤ ge K d n) hq
            refine ge_induction (P := fun z => π' z ∈ lowerCentralSeries K L' L' (n + 1)) (by simp)
              (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (fun k hk z hz => ?_)
              (lie_ge pg qg)
            exact antitone_lowerCentralSeries K L' L' (by omega) (map_mem_lcs π' hz)
          rw [← lie_skew]
          exact neg_mem (this b hb a ha)
        exact key _ hz _ (hc i)
  have approx' : ∀ u ∈ deg K d m, ρ u - π' (lin g u) ∈ lowerCentralSeries K L' L' m := by
    intro u hu
    refine deg_induction (P := fun u => ρ u - π' (lin g u) ∈ lowerCentralSeries K L' L' m)
      (fun l hl => ?_) (by simp) (fun a b ha hb => ?_) (fun s a ha => ?_) hu
    · have : l ≠ [] := by rintro rfl; simp at hl; omega
      exact hl ▸ approx l this
    · rw [map_add, map_add, map_add, add_sub_add_comm]; exact add_mem ha hb
    · rw [map_smul, map_smul, map_smul, ← smul_sub]
      exact (lowerCentralSeries K L' L' m).toSubmodule.smul_mem s ha
  have mid : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = pull g Ψ u v := by
    intro u hu v hv
    have orth : ∀ z ∈ lowerCentralSeries K L' L' m, ∀ w ∈ deg K d m,
        B' z (π' (lin g w)) = 0 := fun z hz w hw =>
      orthogonal_of_lcs hB' h' (i := m) (j := m - 1) (by omega) hz (map_mem_lcs π' (lin_mem g hw))
    have z1 := orth _ (approx' u hu) v hv
    have z2 := orth _ (approx' v hv) u hu
    have z3 : B' (ρ u - π' (lin g u)) (ρ v - π' (lin g v)) = 0 :=
      orthogonal_of_lcs hB' h' (i := m) (j := m) (by omega) (approx' u hu) (approx' v hv)
    rw [pull_apply, lead u hu v hv, lead' _ (lin_mem g hu) _ (lin_mem g hv), ← hf]
    change B' (ρ u) (ρ v) = B' (π' (lin g u)) (π' (lin g v))
    conv_lhs => rw [← sub_add_cancel (ρ u) (π' (lin g u)), ← sub_add_cancel (ρ v) (π' (lin g v))]
    simp only [map_add, LinearMap.add_apply]
    rw [z3, z1, hB'.symm (π' (lin g u)) (ρ v - _), z2]
    simp
  have all : Φ = pull g Ψ := eq_of_middle h1 (h2.pull g) mid
  have ginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have h0 : lin g (vec a) = 0 := by rw [lin_vec, LinearMap.mem_ker.1 ha, map_zero]
    have : vec a = (0 : F K d) := by
      refine no_kernel h1.isInv n1 hd 1 le_rfl hm _ (vec_mem a) fun v _ => ?_
      rw [all, pull_apply, h0, map_zero, LinearMap.zero_apply]
    exact vec_injective (this.trans (map_zero _).symm)
  refine ⟨LinearEquiv.ofInjectiveEndo g ginj, fun u v => ?_⟩
  have : (LinearEquiv.ofInjectiveEndo g ginj).toLinearMap = g := LinearMap.ext fun _ => rfl
  rw [this, all, pull_apply]

end MaximalQuadratic

end
