import QuadraticNote.MainTheorem.AssociatedGraded
import QuadraticNote.MainTheorem.Isometry

/-!
# Algebras which need not be graded

The form of a quadratic algebra of maximal dimension, pulled back to the free algebra, has a part of
degree `2m` and terms of lower degree (`IsTopForm`, `exists_topForm`). `Q h` is the quadratic
algebra defined by an invariant form, and `Isometric` compares two of them.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

variable {m : ℕ} {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K}

/-! ### Invariant forms and their quotients -/

/-- A symmetric invariant form on the free algebra. -/
structure IsInv (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop where
  symm : ∀ u v, Φ u v = Φ v u
  invariant : ∀ u v w, Φ ⁅u, v⁆ w = Φ u ⁅v, w⁆

/-- Terms of degree at most `2m`. -/
structure IsTopForm (m : ℕ) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop extends IsInv Φ where
  bounded : ∀ {a b : ℕ} {u v : F K d}, u ∈ deg K d a → v ∈ deg K d b → 2 * m < a + b → Φ u v = 0

/-- Homogeneous of degree `k`. -/
structure IsHom (k : ℕ) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) : Prop extends IsInv Φ where
  degree : ∀ {a b : ℕ} {u v : F K d}, u ∈ deg K d a → v ∈ deg K d b → a + b ≠ k → Φ u v = 0

variable {Φ Ψ : F K d →ₗ[K] F K d →ₗ[K] K}

lemma IsDegForm.isInv (h : IsDegForm m Φ) : IsInv Φ := ⟨h.symm, h.invariant⟩

/-- The radical of an invariant form is an ideal. -/
def radI (h : IsInv Φ) : LieIdeal K (F K d) :=
  { toSubmodule := LinearMap.ker Φ
    lie_mem := fun {a u} hu => by
      change Φ ⁅a, u⁆ = 0
      refine LinearMap.ext fun w => ?_
      rw [← lie_skew, map_neg, LinearMap.neg_apply, h.invariant,
        show Φ u = 0 from hu, LinearMap.zero_apply, neg_zero, LinearMap.zero_apply] }

/-- The quadratic algebra defined by an invariant form. -/
abbrev Q (h : IsInv Φ) := F K d ⧸ radI h

/-- The quotient map onto `Q h`. -/
def qmk (h : IsInv Φ) : F K d →ₗ⁅K⁆ Q h :=
  { (LieSubmodule.Quotient.mk' (radI h)).toLinearMap with
    map_lie' := fun {_ _} => rfl }

lemma qmk_surjective (h : IsInv Φ) : Function.Surjective (qmk h) :=
  LieSubmodule.Quotient.surjective_mk' _

lemma qmk_eq_zero (h : IsInv Φ) (u : F K d) : qmk h u = 0 ↔ Φ u = 0 := by
  rw [show qmk h u = 0 ↔ u ∈ radI h from LieSubmodule.Quotient.mk_eq_zero']
  rfl

/-- Two elements agree in `Q h` when they pair equally with everything. -/
lemma qmk_eq_qmk (h : IsInv Φ) (u v : F K d) : qmk h u = qmk h v ↔ Φ u = Φ v := by
  rw [← sub_eq_zero, ← map_sub, qmk_eq_zero, map_sub, sub_eq_zero]

/-- The induced form on `Q h`. -/
def qform (h : IsInv Φ) : Q h →ₗ[K] Q h →ₗ[K] K :=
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

lemma qform_mk (h : IsInv Φ) (u v : F K d) : qform h (qmk h u) (qmk h v) = Φ u v := rfl

/-- `Q h₁` and `Q h₂` are isometric. -/
def Isometric (h1 : IsInv Φ) (h2 : IsInv Ψ) : Prop :=
  ∃ f : Q h1 ≃ₗ⁅K⁆ Q h2, ∀ a b, qform h2 (f a) (f b) = qform h1 a b

lemma Isometric.refl (h : IsInv Φ) : Isometric h h := ⟨LieEquiv.refl, fun _ _ => rfl⟩

lemma Isometric.trans {χ : F K d →ₗ[K] F K d →ₗ[K] K} {h1 : IsInv Φ} {h2 : IsInv Ψ}
    {h3 : IsInv χ} (a : Isometric h1 h2) (b : Isometric h2 h3) : Isometric h1 h3 := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  exact ⟨f.trans g, fun u v => (hg (f u) (f v)).trans (hf u v)⟩

/-- A surjective homomorphism onto a quadratic algebra which carries `Φ` to its form. -/
lemma equiv_of_surjective {L : Type*} [LieRing L] [LieAlgebra K L] {B : L →ₗ[K] L →ₗ[K] K}
    (h : IsInv Φ) (nd : ∀ y, (∀ z, B y z = 0) → y = 0) (π : F K d →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) (e : ∀ u v, B (π u) (π v) = Φ u v) :
    ∃ f : Q h ≃ₗ⁅K⁆ L, ∀ u, f (qmk h u) = π u := by
  have ker : LinearMap.ker Φ = LinearMap.ker (π : F K d →ₗ[K] L) := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hu
      refine nd _ fun z => ?_
      obtain ⟨v, rfl⟩ := hπ z
      change B (π u) (π v) = 0
      rw [e, hu, LinearMap.zero_apply]
    · intro hu
      change π u = 0 at hu
      refine LinearMap.ext fun v => ?_
      rw [← e, hu, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  let f : (F K d ⧸ LinearMap.ker Φ) ≃ₗ[K] L :=
    (Submodule.quotEquivOfEq _ _ ker).trans
      ((π : F K d →ₗ[K] L).quotKerEquivOfSurjective hπ)
  have fmk : ∀ u, f (Submodule.Quotient.mk u) = π u := fun _ => rfl
  refine ⟨{ (f : Q h ≃ₗ[K] L) with map_lie' := fun {a b} => ?_ }, fun u => fmk u⟩
  obtain ⟨u, rfl⟩ := qmk_surjective h a
  obtain ⟨v, rfl⟩ := qmk_surjective h b
  change π ⁅u, v⁆ = ⁅π u, π v⁆
  exact LieHom.map_lie _ _ _

/-- Pulling back along an endomorphism of the free algebra. -/
def pullL (θ : F K d →ₗ⁅K⁆ F K d) (Φ : F K d →ₗ[K] F K d →ₗ[K] K) :
    F K d →ₗ[K] F K d →ₗ[K] K := Φ.compl₁₂ θ.toLinearMap θ.toLinearMap

/-- The pull back of an invariant form along a Lie endomorphism is invariant. -/
lemma IsInv.pullL (h : IsInv Φ) (θ : F K d →ₗ⁅K⁆ F K d) : IsInv (pullL θ Φ) where
  symm u v := h.symm _ _
  invariant u v w := by
    change Φ (θ ⁅u, v⁆) (θ w) = Φ (θ u) (θ ⁅v, w⁆)
    rw [LieHom.map_lie, LieHom.map_lie]
    exact h.invariant _ _ _

/-- If `θ` is onto modulo the radical, pulling back along it does not change the algebra. -/
lemma isometric_pullL (h : IsInv Φ) (θ : F K d →ₗ⁅K⁆ F K d)
    (sur : ∀ u, ∃ v, Φ u = Φ (θ v)) : Isometric (h.pullL θ) h := by
  have hs : Function.Surjective ((qmk h).comp θ) := by
    intro y
    obtain ⟨u, rfl⟩ := qmk_surjective h y
    obtain ⟨v, hv⟩ := sur u
    exact ⟨v, ((qmk_eq_qmk h _ _).2 hv).symm⟩
  have nd : ∀ y : Q h, (∀ z, qform h y z = 0) → y = 0 := by
    intro y hy
    obtain ⟨u, rfl⟩ := qmk_surjective h y
    exact (qmk_eq_zero h u).2 (LinearMap.ext fun v => hy (qmk h v))
  obtain ⟨f, hf⟩ := equiv_of_surjective (h.pullL θ) nd ((qmk h).comp θ) hs fun _ _ => rfl
  refine ⟨f, fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := qmk_surjective (h.pullL θ) a
  obtain ⟨v, rfl⟩ := qmk_surjective (h.pullL θ) b
  rw [hf, hf]
  rfl

/-! ### Top forms -/

/-- A top form vanishes on elements whose degrees add up to more than `2m`. -/
lemma IsTopForm.eq_zero_ge (h : IsTopForm m Φ) {a b : ℕ} (hab : 2 * m < a + b) {u v : F K d}
    (hu : u ∈ ge K d a) (hv : v ∈ ge K d b) : Φ u v = 0 := by
  refine ge_induction (P := fun u => Φ u v = 0) (by simp)
    (fun p q hp hq => by simp [hp, hq]) (fun i hi u hu => ?_) hu
  exact ge_induction (P := fun v => Φ u v = 0) (by simp) (fun p q hp hq => by simp [hp, hq])
    (fun j hj v hv => h.bounded hu hv (by omega)) hv

/-- Below and at the middle degree, a top form pairs `deg i` with `deg (2m - i)` without kernel. -/
lemma top_no_kernel [CharZero K] (h : IsInv Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d) (i : ℕ)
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

/-- Every functional on `deg j`, `j ≤ m`, is given by an element of `deg (2m - j)`. -/
lemma top_pair_surj [CharZero K] (h : IsInv Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) (φ : Dual K (deg K d j)) :
    ∃ y ∈ deg K d (2 * m - j), ∀ w : deg K d j, Φ y w = φ w := by
  let p : deg K d (2 * m - j) →ₗ[K] Dual K (deg K d j) :=
    (Φ.domRestrict (deg K d (2 * m - j))).compl₂ (deg K d j).subtype
  have : LinearMap.range p = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range p)]
    have h0 : (LinearMap.range p).dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      rw [Submodule.mem_dualCoannihilator] at hw
      refine Subtype.ext (top_no_kernel h hn hd j hj hjm _ w.2 fun v hv => ?_)
      rw [h.symm]
      exact hw _ ⟨⟨v, hv⟩, rfl⟩
    rw [h0, Submodule.dualAnnihilator_bot]
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 this φ
  exact ⟨y, y.2, fun w => LinearMap.congr_fun hy w⟩

/-- An endomorphism which is the identity up to terms of higher degree is onto modulo the
radical. -/
lemma surj_mod_radical (h : IsTopForm m Φ) (θ : F K d →ₗ⁅K⁆ F K d)
    (hθ : ∀ a, ∀ u ∈ deg K d a, θ u - u ∈ ge K d (a + 1)) : ∀ u, ∃ v, Φ u = Φ (θ v) := by
  let R : Submodule K (F K d) := LinearMap.range (θ : F K d →ₗ[K] F K d) ⊔ LinearMap.ker Φ
  have key : ∀ k a, 2 * m - a = k → ge K d a ≤ R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a hk
      refine ge_le_of fun n hn u hu => ?_
      rcases le_or_gt (2 * m) n with h2 | h2
      · refine Submodule.mem_sup_right (LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_))
        refine free_induction (P := fun v => Φ u v = 0) (by simp)
          (fun p q hp hq => by simp [hp, hq]) (fun b v hv => ?_) v
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · rw [deg_zero, Submodule.mem_bot] at hv
          simp [hv]
        · exact h.bounded hu hv (by omega)
      · have h1 : θ u - u ∈ R := ih (2 * m - (n + 1)) (by omega) (n + 1) rfl (hθ n u hu)
        have h3 : θ u ∈ R := Submodule.mem_sup_left ⟨u, rfl⟩
        have := sub_mem h3 h1
        rwa [sub_sub_cancel] at this
  intro u
  have hu : u ∈ R := by
    refine free_induction (P := fun u => u ∈ R) (zero_mem _) (fun _ _ => add_mem)
      (fun n u hu => ?_) u
    exact key _ n rfl (mem_ge le_rfl hu)
  obtain ⟨p, ⟨v, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hu
  exact ⟨v, by rw [map_add, LinearMap.mem_ker.1 hq, add_zero]; rfl⟩

/-! ### Every algebra of maximal dimension comes from a top form -/

/-- Every quadratic algebra of maximal dimension is `Q Φ` for a top form `Φ` nondegenerate in the
middle. -/
theorem exists_topForm [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (h : lowerCentralSeries K L L (2 * m - 1) = ⊥)
    (hfin : finrank K L = ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i)) :
    ∃ (Φ : F K d →ₗ[K] F K d →ₗ[K] K) (hΦ : IsTopForm m Φ), MidNondeg m Φ ∧
      ∃ f : Q hΦ.toIsInv ≃ₗ⁅K⁆ L, ∀ a b, B (f a) (f b) = qform hΦ.toIsInv a b := by
  let Φ : F K d →ₗ[K] F K d →ₗ[K] K :=
    B.compl₁₂ (π : F K d →ₗ[K] L) (π : F K d →ₗ[K] L)
  have inv : IsInv Φ :=
    { symm := fun u v => hB.symm _ _
      invariant := fun u v w => by
        change B (π ⁅u, v⁆) (π w) = B (π u) (π ⁅v, w⁆)
        rw [LieHom.map_lie, LieHom.map_lie]
        exact hB.invariant _ _ _ }
  -- `π` kills the degrees from `2m` on
  have large : ∀ n, 2 * m ≤ n → ∀ u ∈ deg K d n, π u = 0 := by
    intro n hn u hu
    refine deg_induction (P := fun u => π u = 0) (fun l hl => ?_) (by simp)
      (fun a b ha hb => by simp [ha, hb]) (fun c a ha => by simp [ha]) hu
    have h1 := map_mem_lcs π (word_mem (K := K) l)
    have h2 := (antitone_lowerCentralSeries K L L
      (show 2 * m - 1 ≤ l.length - 1 by omega)) h1
    rw [h] at h2
    exact h2
  have bounded : ∀ a b, 2 * m < a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ u v = 0 := by
    intro a
    induction a with
    | zero =>
      intro b _ u hu v _
      rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    | succ a ih =>
      intro b hab u hu v hv
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · change B (π u) (π v) = 0
        rw [large b (by omega) v hv, map_zero]
      refine deg_induction (P := fun u => Φ u v = 0) (fun l hl => ?_) (by simp)
        (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hu
      rcases l with _ | ⟨j, l⟩
      · simp at hl
      have hl' : l.length = a := by simpa using hl
      have hne : l ≠ [] := by rintro rfl; simp at hl'; omega
      rw [word_cons j hne, ← lie_skew, map_neg, LinearMap.neg_apply, inv.invariant,
        ih (b + 1) (by omega) _ (hl' ▸ word_mem l) _ (lie_x_mem j hv), neg_zero]
  have hΦ : IsTopForm m Φ :=
    { inv with bounded := fun hu hv hab => bounded _ _ hab _ hu _ hv }
  obtain ⟨Φ0, -, n0, top, -, -⟩ := associated_graded hB π hπ hd hm h hfin
  have nd : MidNondeg m Φ := by
    intro u hu h0
    refine n0 u hu fun v hv => ?_
    rw [top m m (by omega) u hu v hv]
    exact h0 v hv
  obtain ⟨f, hf⟩ := equiv_of_surjective hΦ.toIsInv hB.nondegenerate π hπ fun _ _ => rfl
  refine ⟨Φ, hΦ, nd, f, fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := qmk_surjective hΦ.toIsInv a
  obtain ⟨v, rfl⟩ := qmk_surjective hΦ.toIsInv b
  rw [hf, hf]
  rfl

end MaximalQuadratic

end
