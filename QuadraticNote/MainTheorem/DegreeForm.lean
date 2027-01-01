import QuadraticNote.FreeLie.Embedding
import QuadraticNote.MainTheorem.Bound

/-!
# Part (b): the bound is attained

For a symmetric invariant form `Φ` of degree `2m` on the free algebra (`IsDegForm`) which is
nondegenerate on the middle degree (`MidNondeg`), the quotient `N h` of the free algebra by the
radical of `Φ` is quadratic, of maximal dimension and of index exactly `2m - 1`
(`attained`, `index_eq`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- A symmetric invariant form on the free algebra. -/
structure IsInv (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop where
  symm : ∀ u v, Φ u v = Φ v u
  invariant : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆

/-- Homogeneous of degree `k`. -/
structure IsHom (k : ℕ) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop extends IsInv Φ where
  degree : ∀ {a b : ℕ} {u v : F K d}, u ∈ deg K d a → v ∈ deg K d b → a + b ≠ k → Φ u v = 0

/-- A symmetric invariant form on the free algebra pairing only degrees adding up to `2m`. -/
structure IsDegForm (m : ℕ) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop where
  symm : ∀ u v, Φ u v = Φ v u
  invariant : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆
  degree : ∀ {a b : ℕ} {u v : F K d}, u ∈ deg K d a → v ∈ deg K d b → a + b ≠ 2 * m → Φ u v = 0

/-- Nondegeneracy on the middle degree. -/
def MidNondeg (m : ℕ) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop :=
  ∀ u ∈ deg K d m, (∀ v ∈ deg K d m, Φ u v = 0) → u = 0

variable {m : ℕ} {Φ : F K d →ₗ[K] F K d →ₗ[K] K}

lemma IsDegForm.isInv (h : IsDegForm m Φ) : IsInv Φ := ⟨h.symm, h.invariant⟩

/-- `Φ u v` only sees the component of `v` in the complementary degree. -/
lemma eq_zero_of_forall (h : IsDegForm m Φ) {a : ℕ} {u : F K d} (hu : u ∈ deg K d a)
    (h0 : ∀ v ∈ deg K d (2 * m - a), Φ u v = 0) (v : F K d) : Φ u v = 0 := by
  refine free_induction (P := fun v => Φ u v = 0) (by simp) (fun a b ha hb => by simp [ha, hb])
    (fun n w hw => ?_) v
  by_cases hn : a + n = 2 * m
  · exact h0 w (by rwa [show 2 * m - a = n by omega])
  · exact h.degree hu hw hn

/-- A form of degree `2m` is determined by its middle block. -/
lemma eq_of_middle {Ψ : F K d →ₗ[K] F K d →ₗ[K] K} (h : IsDegForm m Φ) (h' : IsDegForm m Ψ)
    (hmid : ∀ u ∈ deg K d m, ∀ v ∈ deg K d m, Φ u v = Ψ u v) : Φ = Ψ := by
  have low : ∀ k i, i ≤ m → m - i = k → ∀ u ∈ deg K d i, ∀ v ∈ deg K d (2 * m - i),
      Φ u v = Ψ u v := by
    intro k
    induction k with
    | zero =>
      intro i hi hk u hu v hv
      obtain rfl : i = m := by omega
      exact hmid u hu v (by rwa [show 2 * i - i = i by omega] at hv)
    | succ k ih =>
      intro i hi hk u hu v hv
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [deg_zero, Submodule.mem_bot] at hu
        simp [hu]
      have key : ∀ l : List (Fin d), l.length = 2 * m - i → Φ u (word l) = Ψ u (word l) := by
        rintro (_ | ⟨j, l⟩) hl
        · simp [wrd]
        have hl' : l.length = 2 * m - (i + 1) := by simp at hl; omega
        have hne : l ≠ [] := by rintro rfl; simp at hl'; omega
        rw [word_cons j hne, ← h.invariant, ← h'.invariant]
        refine ih (i + 1) (by omega) (by omega) _ ?_ _ (hl' ▸ word_mem l)
        rw [← lie_skew]
        exact neg_mem (lie_x_mem j hu)
      exact deg_induction (P := fun v => Φ u v = Ψ u v) key (by simp)
        (fun a b ha hb => by simp [ha, hb]) (fun c a ha => by simp [ha]) hv
  have hom : ∀ i j, ∀ u ∈ deg K d i, ∀ v ∈ deg K d j, Φ u v = Ψ u v := by
    intro i j u hu v hv
    by_cases hij : i + j = 2 * m
    · rcases le_or_gt i m with hi | hi
      · exact low _ i hi rfl u hu v (by rwa [show 2 * m - i = j by omega])
      · rw [h.symm, h'.symm]
        exact low _ j (by omega) rfl v hv u (by rwa [show 2 * m - j = i by omega])
    · rw [h.degree hu hv hij, h'.degree hu hv hij]
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  refine free_induction (P := fun u => Φ u v = Ψ u v) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun i u hu => ?_) u
  exact free_induction (P := fun v => Φ u v = Ψ u v) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun j v hv => hom i j u hu v hv) v

/-- Below and at the middle degree, an invariant form pairs `deg i` with `deg (2m - i)` without kernel. -/
theorem no_kernel [CharZero K] (h : IsInv Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d) (i : ℕ)
    (hi : 1 ≤ i) (him : i ≤ m) (u : F K d) (hu : u ∈ deg K d i)
    (h0 : ∀ v ∈ deg K d (2 * m - i), Φ u v = 0) : u = 0 := by
  induction hk : m - i generalizing i u with
  | zero =>
    obtain rfl : i = m := by omega
    exact hn u hu fun v hv => h0 v (by rwa [show 2 * i - i = i by omega])
  | succ k ih =>
    refine eq_zero_of_central hd hi hu fun j => ?_
    refine ih (i + 1) (by omega) (by omega) _ (lie_x_mem j hu) (fun w hw => ?_) (by omega)
    have h2 := h0 ⁅x j, w⁆ (by
      have := lie_x_mem j hw
      rwa [show 2 * m - (i + 1) + 1 = 2 * m - i by omega] at this)
    rw [← h.invariant] at h2
    rw [← lie_skew, map_neg, LinearMap.neg_apply, h2, neg_zero]

/-- The radical of `Φ`. -/
def radical (h : IsDegForm m Φ) : LieIdeal K (F K d) :=
  { toSubmodule := LinearMap.ker Φ
    lie_mem := fun {a u} hu => by
      change Φ ⁅a, u⁆ = 0
      refine LinearMap.ext fun w => ?_
      rw [← lie_skew, map_neg, LinearMap.neg_apply, h.invariant,
        show Φ u = 0 from hu, LinearMap.zero_apply, neg_zero, LinearMap.zero_apply] }

/-- The quadratic algebra `n(Φ)`. -/
abbrev N (h : IsDegForm m Φ) := F K d ⧸ radical h

variable (h : IsDegForm m Φ)

/-- The quotient map onto `n(Φ)`. -/
def mk : F K d →ₗ[K] N h := (LieSubmodule.Quotient.mk' (radical h)).toLinearMap

lemma mk_surjective : Function.Surjective (mk h) := LieSubmodule.Quotient.surjective_mk' _

/-- The kernel of the quotient map is the radical of `Φ`. -/
lemma mk_eq_zero (u : F K d) : mk h u = 0 ↔ ∀ v, Φ u v = 0 := by
  rw [show mk h u = 0 ↔ u ∈ radical h from LieSubmodule.Quotient.mk_eq_zero']
  exact ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext h⟩

lemma mk_lie (u v : F K d) : mk h ⁅u, v⁆ = ⁅mk h u, mk h v⁆ := rfl

/-- The quotient map as a morphism of Lie algebras. -/
def mkLie : F K d →ₗ⁅K⁆ N h := { mk h with map_lie' := fun {a b} => mk_lie h a b }

include h in
/-- `n(Φ)` vanishes in degrees `≥ 2m`. -/
lemma mk_of_large {n : ℕ} (hn : 2 * m ≤ n) {u : F K d} (hu : u ∈ deg K d n) : mk h u = 0 := by
  rw [mk_eq_zero]
  refine eq_zero_of_forall h hu fun v hv => ?_
  rw [show 2 * m - n = 0 by omega, deg_zero, Submodule.mem_bot] at hv
  simp [hv]

/-- The sum of the components of degrees `1, …, 2m - 1`. -/
def total : ((i : Finset.Icc 1 (2 * m - 1)) → deg K d i) →ₗ[K] N h :=
  ∑ i : Finset.Icc 1 (2 * m - 1), mk h ∘ₗ (deg K d i).subtype ∘ₗ LinearMap.proj i

lemma total_apply (f : (i : Finset.Icc 1 (2 * m - 1)) → deg K d i) :
    total h f = ∑ i, mk h (f i : F K d) := by
  simp [total]

/-- `n(Φ)` is spanned by the degrees `1, …, 2m - 1`. -/
lemma total_surjective : Function.Surjective (total h) := by
  have : (⨆ n, deg K d n) ≤
      (LinearMap.range (total h)).comap (mk h) := by
    refine iSup_le fun n u hu => ?_
    rw [Submodule.mem_comap]
    by_cases hn : n ∈ Finset.Icc 1 (2 * m - 1)
    · refine ⟨Pi.single (M := fun i : Finset.Icc 1 (2 * m - 1) => deg K d i)
        ⟨n, hn⟩ ⟨u, hu⟩, ?_⟩
      rw [total_apply, Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj]
        simp
      · simp
    · rw [Finset.mem_Icc] at hn
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [deg_zero, Submodule.mem_bot] at hu
        simp [hu]
      · rw [mk_of_large h (by omega) hu]
        exact zero_mem _
  intro y
  obtain ⟨u, rfl⟩ := mk_surjective h y
  rw [iSup_deg] at this
  exact this Submodule.mem_top

variable (m Φ) in
/-- The pairing of `deg i` with `deg (2m - i)`. -/
def pairing (i : ℕ) : deg K d i →ₗ[K] Dual K (deg K d (2 * m - i)) :=
  (Φ.domRestrict (deg K d i)).compl₂ (deg K d (2 * m - i)).subtype

lemma pairing_apply (i : ℕ) (u : deg K d i) (v : deg K d (2 * m - i)) :
    pairing m Φ i u v = Φ (u : F K d) (v : F K d) := rfl

lemma ker_total :
    LinearMap.ker (total h) =
      Submodule.pi Set.univ fun i : Finset.Icc 1 (2 * m - 1) =>
        LinearMap.ker (pairing m Φ i) := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro hf i
    refine LinearMap.ext fun v => ?_
    rw [pairing_apply, LinearMap.zero_apply]
    rw [total_apply, ← map_sum, mk_eq_zero] at hf
    have := hf v
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at this
    · exact this
    · intro j _ hj
      refine h.degree (f j).2 v.2 ?_
      have h1 := Finset.mem_Icc.1 i.2
      have h2 : (j : ℕ) ≠ i := fun e => hj (Subtype.ext e)
      omega
    · simp
  · intro hf
    rw [total_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mk_eq_zero]
    exact eq_zero_of_forall h (f i).2 fun v hv => LinearMap.congr_fun (hf i) ⟨v, hv⟩

include h in
/-- The part of degree `i` of `n(Φ)` has the dimension of degree `min i (2m - i)`. -/
lemma finrank_range_pairing [CharZero K] (hn : MidNondeg m Φ) (hd : 2 ≤ d) {i : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2 * m - 1) :
    finrank K (LinearMap.range (pairing m Φ i)) =
      finrank K (deg K d (min i (2 * m - i))) := by
  rcases le_or_gt i m with him | him
  · rw [min_eq_left (by omega)]
    refine LinearMap.finrank_range_of_inj ?_
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    exact Subtype.ext (no_kernel h.isInv hn hd i hi him _ u.2 fun v hv => LinearMap.congr_fun hu ⟨v, hv⟩)
  · rw [min_eq_right (by omega)]
    have : LinearMap.range (pairing m Φ i) = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := LinearMap.range (pairing m Φ i))]
      have h0 : (LinearMap.range
          (pairing m Φ i)).dualCoannihilator = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [Submodule.mem_dualCoannihilator] at hv
        refine Subtype.ext (no_kernel h.isInv hn hd (2 * m - i) (by omega) (by omega) _ v.2
          fun u hu => ?_)
        rw [show 2 * m - (2 * m - i) = i by omega] at hu
        rw [h.symm]
        exact hv _ ⟨⟨u, hu⟩, rfl⟩
      rw [h0, Submodule.dualAnnihilator_bot]
    rw [this, finrank_top, Subspace.dual_finrank_eq]

/-- The dimension of `n(Φ)`. -/
theorem finrank_N [CharZero K] (hn : MidNondeg m Φ) (hd : 2 ≤ d) :
    finrank K (N h) =
      ∑ i ∈ Finset.Icc 1 (2 * m - 1), finrank K (deg K d (min i (2 * m - i))) := by
  have h1 := (total h).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (total_surjective h), finrank_top] at h1
  have h2 : finrank K (LinearMap.ker (total h)) =
      ∑ i : Finset.Icc 1 (2 * m - 1),
        finrank K (LinearMap.ker (pairing m Φ i)) := by
    rw [ker_total h, ← finrank_pi_fintype]
    exact LinearEquiv.finrank_eq
      { toFun := fun f i => ⟨f.1 i, f.2 i (Set.mem_univ _)⟩
        invFun := fun g => ⟨fun i => g i, fun i _ => (g i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h3 : finrank K ((i : Finset.Icc 1 (2 * m - 1)) → deg K d i) =
      (∑ i : Finset.Icc 1 (2 * m - 1),
        finrank K (deg K d (min (i : ℕ) (2 * m - i)))) +
      ∑ i : Finset.Icc 1 (2 * m - 1),
        finrank K (LinearMap.ker (pairing m Φ i)) := by
    rw [finrank_pi_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := Finset.mem_Icc.1 i.2
    rw [← finrank_range_pairing h hn hd h1.1 h1.2, LinearMap.finrank_range_add_finrank_ker]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (2 * m - 1))
    fun i => finrank K (deg K d (min i (2 * m - i)))]
  omega

/-- The induced form on `n(Φ)`. -/
def form : N h →ₗ[K] N h →ₗ[K] K :=
  let R := LinearMap.ker Φ
  have hR : ∀ u : F K d, R ≤ LinearMap.ker (Φ u) := fun u v hv => by
    rw [LinearMap.mem_ker, h.symm, show Φ v = 0 from hv, LinearMap.zero_apply]
  let f : F K d →ₗ[K] Dual K (F K d ⧸ R) :=
    { toFun := fun u => R.liftQ (Φ u) (hR u)
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  R.liftQ f fun u hu => by
    change f u = 0
    ext v
    exact LinearMap.congr_fun hu v

lemma form_mk (u v : F K d) : form h (mk h u) (mk h v) = Φ u v := rfl

/-- The induced form makes `n(Φ)` quadratic. -/
lemma isQuadratic_form : IsQuadratic (form h) where
  symm a b := by
    obtain ⟨u, rfl⟩ := mk_surjective h a
    obtain ⟨v, rfl⟩ := mk_surjective h b
    exact h.symm u v
  invariant a b c := by
    obtain ⟨u, rfl⟩ := mk_surjective h a
    obtain ⟨v, rfl⟩ := mk_surjective h b
    obtain ⟨w, rfl⟩ := mk_surjective h c
    exact h.invariant u v w
  nondegenerate a ha := by
    obtain ⟨u, rfl⟩ := mk_surjective h a
    exact (mk_eq_zero h u).2 fun v => ha (mk h v)

lemma sum_reflect (w : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 (2 * m - 1), w (min i (2 * m - i)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), w i + ∑ i ∈ Finset.Icc 1 m, w i := by
  have hsplit : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun i h h' => by
    simp only [Finset.mem_Icc] at h h'; omega), add_comm]
  congr 1
  · refine Finset.sum_nbij' (fun i => 2 * m - i) (fun i => 2 * m - i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi
    all_goals simp only [Finset.mem_Icc] at hi ⊢
    all_goals first
      | omega
      | (congr 1; omega)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [min_eq_left (by omega)]

/-- **(b)** `n(Φ)` is quadratic, `C^{2m} = 0`, and it attains the bound. -/
theorem attained [CharZero K] (hn : MidNondeg m Φ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    IsQuadratic (form h) ∧
    lowerCentralSeries K (N h) (N h) (2 * m - 1) = ⊥ ∧
    finrank K (N h) = ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i) := by
  refine ⟨isQuadratic_form h, ?_, ?_⟩
  · rw [← LieSubmodule.toSubmodule_eq_bot, eq_bot_iff]
    refine (lcs_le_map (mkLie h) (mk_surjective h) _).trans ?_
    rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun n hn u hu => ?_
    exact mk_of_large h (by omega) hu
  · rw [finrank_N h hn hd]
    exact sum_reflect (fun i => finrank K (deg K d i)) m hm

/-- **(b)**, continued: the index is exactly `2m - 1`. -/
theorem index_eq [CharZero K] (hn : MidNondeg m Φ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    lowerCentralSeries K (N h) (N h) (2 * m - 2) ≠ ⊥ := by
  intro h2
  have zero : ∀ v ∈ deg K d (2 * m - 1), mk h v = 0 := by
    intro v hv
    refine deg_induction (P := fun v => mk h v = 0) (fun l hl => ?_) (by simp)
      (fun a b ha hb => by simp [ha, hb]) (fun c a ha => by simp [ha]) hv
    have := map_mem_lcs (mkLie h) (word_mem (K := K) l)
    rw [hl, show 2 * m - 1 - 1 = 2 * m - 2 by omega, h2] at this
    exact this
  let i : Fin d := ⟨0, by omega⟩
  have hx : (x i : F K d) = 0 := by
    refine no_kernel h.isInv hn hd 1 le_rfl hm _ (x_mem i) fun v hv => ?_
    rw [h.symm]
    exact (mk_eq_zero h v).1 (zero v hv) _
  have := congrArg (α (K := K) (d := d)) hx
  rw [α_x, map_zero, t, MonoidAlgebra.single_eq_zero] at this
  exact one_ne_zero this

end MaximalQuadratic

end
