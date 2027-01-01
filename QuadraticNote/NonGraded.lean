import QuadraticNote.Existence
import QuadraticNote.AssociatedGraded
import QuadraticNote.Isometry

/-!
Algebras of maximal dimension which need not be graded. The form pulled back to the free algebra has
a top part of degree `2m` and terms of lower degree.

* `normal_form`: all terms of degree `≤ m + 1` can be removed. Hence for index `3` every such
  algebra is graded.
* `exists_not_graded`: if there are more than `d * dim F₂` independent invariant forms of degree
  `2m - 1`, then some such algebra is not isometric to any graded one.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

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

def radI (h : IsInv Φ) : LieIdeal K (F K d) :=
  { toSubmodule := LinearMap.ker Φ
    lie_mem := fun {a u} hu => by
      change Φ ⁅a, u⁆ = 0
      refine LinearMap.ext fun w => ?_
      rw [← lie_skew, map_neg, LinearMap.neg_apply, h.invariant,
        show Φ u = 0 from hu, LinearMap.zero_apply, neg_zero, LinearMap.zero_apply] }

/-- The quadratic algebra defined by an invariant form. -/
abbrev Q (h : IsInv Φ) := F K d ⧸ radI h

def qmk (h : IsInv Φ) : F K d →ₗ⁅K⁆ Q h :=
  { (LieSubmodule.Quotient.mk' (radI h)).toLinearMap with
    map_lie' := fun {_ _} => rfl }

lemma qmk_surjective (h : IsInv Φ) : Function.Surjective (qmk h) :=
  LieSubmodule.Quotient.surjective_mk' _

lemma qmk_eq_zero (h : IsInv Φ) (u : F K d) : qmk h u = 0 ↔ Φ u = 0 := by
  rw [show qmk h u = 0 ↔ u ∈ radI h from LieSubmodule.Quotient.mk_eq_zero']
  rfl

lemma qmk_eq_qmk (h : IsInv Φ) (u v : F K d) : qmk h u = qmk h v ↔ Φ u = Φ v := by
  rw [← sub_eq_zero, ← map_sub, qmk_eq_zero, map_sub, sub_eq_zero]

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

/-! ### Degrees -/

lemma ge_le_of {a : ℕ} {S : Submodule K (F K d)} (h : ∀ n, a ≤ n → deg K d n ≤ S) :
    ge K d a ≤ S := iSup₂_le h

lemma ge_anti {a b : ℕ} (h : a ≤ b) : ge K d b ≤ ge K d a :=
  ge_le_of fun _ hn _ hu => mem_ge (h.trans hn) hu

lemma ge_split {a : ℕ} {u : F K d} (hu : u ∈ ge K d a) :
    ∃ y ∈ deg K d a, u - y ∈ ge K d (a + 1) := by
  have : ge K d a ≤ deg K d a ⊔ ge K d (a + 1) := ge_le_of fun n hn v hv => by
    rcases hn.eq_or_lt with rfl | hn
    · exact Submodule.mem_sup_left hv
    · exact Submodule.mem_sup_right (mem_ge (show a + 1 ≤ n by omega) hv)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (this hu)
  exact ⟨y, hy, by rwa [add_sub_cancel_left]⟩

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

/-! ### Removing the low degrees -/

/-- One step: the terms of degree `n ≤ m + 1` are removed, without touching those above. -/
lemma remove_degree [CharZero K] (h : IsTopForm m Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d)
    (hm : 2 ≤ m) {n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m + 1) :
    ∃ θ : F K d →ₗ⁅K⁆ F K d, (∀ a, ∀ u ∈ deg K d a, θ u - u ∈ ge K d (a + 1)) ∧
      (∀ a b, n < a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ (θ u) (θ v) = Φ u v) ∧
      (∀ a b, a + b = n → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ (θ u) (θ v) = 0) := by
  set s := 2 * m - n with hs
  have hs1 : 1 ≤ s := by omega
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy : ∀ i : Fin d, ∃ y ∈ deg K d (1 + s),
      ∀ w ∈ deg K d (n - 1), Φ y w = (n : K)⁻¹ * Φ (x i) w := by
    intro i
    obtain ⟨y, hy, e⟩ := top_pair_surj h.toIsInv hn hd (j := n - 1) (by omega) (by omega)
      ((n : K)⁻¹ • (Φ (x i)).domRestrict (deg K d (n - 1)))
    refine ⟨y, by rwa [show 1 + s = 2 * m - (n - 1) by omega], fun w hw => ?_⟩
    exact e ⟨w, hw⟩
  choose y ymem yval using hy
  let θ : F K d →ₗ⁅K⁆ F K d := FreeLieAlgebra.lift K fun i => x i - y i
  have θx : ∀ i, θ (x i) = x i - y i := fun i => FreeLieAlgebra.lift_of_apply _ _
  let P : ℕ → F K d → Prop := fun a u =>
    ∃ e ∈ deg K d (a + s), ∃ f ∈ ge K d (a + s + 1), θ u = u - e + f ∧
      ∀ b w, a + b = n → w ∈ deg K d b → Φ e w = (a : K) * (n : K)⁻¹ * Φ u w
  have words : ∀ l : List (Fin d), l ≠ [] → P l.length (word l) := by
    refine pos_induction (P := P) (fun i => ?_) ?_
    · refine ⟨y i, ymem i, 0, zero_mem _, by rw [θx, add_zero], fun b w hb hw => ?_⟩
      rw [Nat.cast_one, one_mul]
      exact yval i w (by rwa [show n - 1 = b by omega])
    · rintro i a u ha hu ⟨e, he, f, hf, eq, val⟩
      have hxi : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
      have hyi : y i ∈ ge K d (1 + s) := mem_ge le_rfl (ymem i)
      have heg : e ∈ ge K d (a + s) := mem_ge le_rfl he
      refine ⟨⁅y i, u⁆ + ⁅x i, e⁆, add_mem ?_ ?_,
        ⁅x i, f⁆ + ⁅y i, e⁆ - ⁅y i, f⁆, sub_mem (add_mem ?_ ?_) ?_, ?_, ?_⟩
      · rw [show a + 1 + s = 1 + s + a by omega]
        exact lie_mem (ymem i) hu
      · rw [show a + 1 + s = a + s + 1 by omega]
        exact lie_x_mem i he
      · exact ge_anti (by omega) (lie_ge hxi hf)
      · exact ge_anti (by omega) (lie_ge hyi heg)
      · exact ge_anti (by omega) (lie_ge hyi hf)
      · rw [LieHom.map_lie, θx, eq]
        simp only [sub_lie, lie_add, lie_sub]
        abel
      · intro b w hb hw
        have hxw : ⁅x i, w⁆ ∈ deg K d (b + 1) := lie_x_mem i hw
        have e1 : Φ ⁅y i, u⁆ w = (n : K)⁻¹ * Φ ⁅x i, u⁆ w := by
          rw [h.invariant, h.invariant]
          refine yval i _ ?_
          rw [show n - 1 = a + b by omega]
          exact lie_mem hu hw
        have e2 : Φ ⁅x i, e⁆ w = (a : K) * (n : K)⁻¹ * Φ ⁅x i, u⁆ w := by
          rw [← lie_skew (x i) e, ← lie_skew (x i) u]
          simp only [map_neg, LinearMap.neg_apply]
          rw [h.invariant, h.invariant, val (b + 1) _ (by omega) hxw, mul_neg]
        rw [map_add, LinearMap.add_apply, e1, e2]
        push_cast
        ring
  have main : ∀ a, ∀ u ∈ deg K d a, P a u := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      exact ⟨0, zero_mem _, 0, zero_mem _, by simp [hu], by simp [hu]⟩
    refine deg_induction (P := P a) (fun l hl => ?_)
      ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp⟩ ?_ ?_ hu
    · have : l ≠ [] := by rintro rfl; simp at hl; omega
      exact hl ▸ words l this
    · rintro p q ⟨e, he, f, hf, eq, val⟩ ⟨e', he', f', hf', eq', val'⟩
      refine ⟨e + e', add_mem he he', f + f', add_mem hf hf', ?_, fun b w hb hw => ?_⟩
      · rw [map_add, eq, eq']; abel
      · simp only [map_add, LinearMap.add_apply, val b w hb hw, val' b w hb hw, mul_add]
    · rintro c p ⟨e, he, f, hf, eq, val⟩
      refine ⟨c • e, Submodule.smul_mem _ c he, c • f, Submodule.smul_mem _ c hf, ?_,
        fun b w hb hw => ?_⟩
      · rw [map_smul, eq, smul_add, smul_sub]
      · simp only [map_smul, LinearMap.smul_apply, val b w hb hw, smul_eq_mul]
        ring
  have expand : ∀ a b, n ≤ a + b → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ∀ e ∈ deg K d (a + s), ∀ f ∈ ge K d (a + s + 1), ∀ e' ∈ deg K d (b + s),
      ∀ f' ∈ ge K d (b + s + 1),
      Φ (u - e + f) (v - e' + f') = Φ u v - Φ u e' - Φ e v := by
    intro a b hab u hu v hv e he f hf e' he' f' hf'
    have gu : u ∈ ge K d a := mem_ge le_rfl hu
    have gv : v ∈ ge K d b := mem_ge le_rfl hv
    have ge1 : e ∈ ge K d (a + s) := mem_ge le_rfl he
    have ge2 : e' ∈ ge K d (b + s) := mem_ge le_rfl he'
    have z1 := h.eq_zero_ge (by omega) gu hf'
    have z2 := h.eq_zero_ge (by omega) ge1 ge2
    have z3 := h.eq_zero_ge (by omega) ge1 hf'
    have z4 := h.eq_zero_ge (by omega) hf gv
    have z5 := h.eq_zero_ge (by omega) hf ge2
    have z6 := h.eq_zero_ge (by omega) hf hf'
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z1, z2, z3, z4, z5, z6]
    ring
  refine ⟨θ, fun a u hu => ?_, fun a b hab u hu v hv => ?_, fun a b hab u hu v hv => ?_⟩
  · obtain ⟨e, he, f, hf, eq, -⟩ := main a u hu
    rw [eq, show u - e + f - u = f - e by abel]
    exact sub_mem (ge_anti (by omega) hf) (mem_ge (by omega) he)
  · obtain ⟨e, he, f, hf, eq, -⟩ := main a u hu
    obtain ⟨e', he', f', hf', eq', -⟩ := main b v hv
    rw [eq, eq', expand a b (by omega) u hu v hv e he f hf e' he' f' hf',
      h.bounded hu he' (by omega), h.bounded he hv (by omega), sub_zero, sub_zero]
  · obtain ⟨e, he, f, hf, eq, val⟩ := main a u hu
    obtain ⟨e', he', f', hf', eq', val'⟩ := main b v hv
    rw [eq, eq', expand a b (by omega) u hu v hv e he f hf e' he' f' hf', h.symm u e',
      val' a u (by omega) hu, val b v hab hv, h.symm v u]
    have : (a : K) + b = n := by exact_mod_cast hab
    field_simp
    linear_combination (-(Φ u v)) * this

/-- **Normal form.** Every algebra of maximal dimension is isometric to one whose form has no terms
of degree `≤ m + 1`, with the same top part. -/
theorem normal_form [CharZero K] (h : IsTopForm m Φ) (hn : MidNondeg m Φ) (hd : 2 ≤ d)
    (hm : 2 ≤ m) :
    ∃ (Φ' : F K d →ₗ[K] F K d →ₗ[K] K) (h' : IsTopForm m Φ'), MidNondeg m Φ' ∧
      Isometric h'.toIsInv h.toIsInv ∧
      (∀ a b, a + b = 2 * m → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = Φ u v) ∧
      (∀ a b, a + b ≤ m + 1 → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = 0) := by
  have step : ∀ j, j ≤ m →
      ∃ (Φ' : F K d →ₗ[K] F K d →ₗ[K] K) (h' : IsTopForm m Φ'), MidNondeg m Φ' ∧
        Isometric h'.toIsInv h.toIsInv ∧
        (∀ a b, a + b = 2 * m → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = Φ u v) ∧
        (∀ a b, m + 1 - j < a + b → a + b ≤ m + 1 →
          ∀ u ∈ deg K d a, ∀ v ∈ deg K d b, Φ' u v = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Φ, h, hn, Isometric.refl _, fun _ _ _ _ _ _ _ => rfl, fun a b h1 h2 => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨Φ1, h1, n1, iso, top, zero⟩ := ih (by omega)
      obtain ⟨θ, high, above, at_⟩ :=
        remove_degree h1 n1 hd hm (n := m + 1 - j) (by omega) (by omega)
      have h2 : IsTopForm m (pullL θ Φ1) :=
        { h1.toIsInv.pullL θ with
          bounded := fun {a b u v} hu hv hab => by
            change Φ1 (θ u) (θ v) = 0
            rw [above a b (by omega) u hu v hv, h1.bounded hu hv hab] }
      refine ⟨pullL θ Φ1, h2, ?_, ?_, ?_, ?_⟩
      · intro u hu h0
        refine n1 u hu fun v hv => ?_
        rw [← above m m (by omega) u hu v hv]
        exact h0 v hv
      · exact (isometric_pullL h1.toIsInv θ (surj_mod_radical h1 θ high)).trans iso
      · intro a b hab u hu v hv
        change Φ1 (θ u) (θ v) = Φ u v
        rw [above a b (by omega) u hu v hv, top a b hab u hu v hv]
      · intro a b hlt hle u hu v hv
        change Φ1 (θ u) (θ v) = 0
        rcases eq_or_ne (a + b) (m + 1 - j) with e | e
        · exact at_ a b e u hu v hv
        · rw [above a b (by omega) u hu v hv]
          exact zero a b (by omega) hle u hu v hv
  obtain ⟨Φ', h', n', iso, top, zero⟩ := step m le_rfl
  refine ⟨Φ', h', n', iso, top, fun a b hab u hu v hv => ?_⟩
  by_cases h1 : 1 < a + b
  · exact zero a b (by omega) hab u hu v hv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  · obtain rfl : b = 0 := by omega
    rw [deg_zero, Submodule.mem_bot] at hv
    simp [hv]

/-- **Index 3.** For `m = 2` the normal form is graded. -/
theorem graded_of_index_three [CharZero K] (h : IsTopForm 2 Φ) (hn : MidNondeg 2 Φ) (hd : 2 ≤ d) :
    ∃ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm 2 Ψ), MidNondeg 2 Ψ ∧
      Isometric hΨ.isInv h.toIsInv := by
  obtain ⟨Ψ, h', n', iso, -, zero⟩ := normal_form h hn hd le_rfl
  have hΨ : IsDegForm 2 Ψ :=
    { symm := h'.symm
      invariant := h'.invariant
      degree := fun {a b u v} hu hv hab => by
        rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
        · exact zero a b (by omega) u hu v hv
        · exact h'.bounded hu hv hgt }
  exact ⟨Ψ, hΨ, n', iso⟩

/-! ### Every algebra of maximal dimension comes from a top form -/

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

/-- **Every** quadratic algebra of index `3` and maximal dimension is graded. -/
theorem index_three_is_graded [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B)
    (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (hd : 2 ≤ d)
    (h : lowerCentralSeries K L L 3 = ⊥)
    (hfin : finrank K L = ∑ i ∈ Finset.Icc 1 1, finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 2, finrank K (deg K d i)) :
    ∃ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm 2 Ψ), MidNondeg 2 Ψ ∧
      ∃ f : Q hΨ.isInv ≃ₗ⁅K⁆ L, ∀ a b, B (f a) (f b) = qform hΨ.isInv a b := by
  obtain ⟨Φ, hΦ, nd, f, hf⟩ := exists_topForm (m := 2) hB π hπ hd (by omega) h hfin
  obtain ⟨Ψ, hΨ, n', g, hg⟩ := graded_of_index_three hΦ nd hd
  exact ⟨Ψ, hΨ, n', g.trans f, fun a b => (hf _ _).trans (hg a b)⟩

/-! ### The obstruction in degree `2m - 1` -/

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

variable (K d) in
/-- Derivations raising the degree of the generators by one. -/
def derOne : Submodule K (LieDerivation K (F K d) (F K d)) where
  carrier := {D | ∀ i, D (x i) ∈ deg K d 2}
  add_mem' ha hb i := add_mem (ha i) (hb i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha i := Submodule.smul_mem _ c (ha i)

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

/-- The symmetric part of `D` with respect to `T`. -/
def delta (T : F K d →ₗ[K] F K d →ₗ[K] K) :
    derOne K d →ₗ[K] (F K d →ₗ[K] F K d →ₗ[K] K) where
  toFun D := T.comp (D.1 : F K d →ₗ[K] F K d) + T.compl₂ (D.1 : F K d →ₗ[K] F K d)
  map_add' D E := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change T (D.1 u + E.1 u) v + T u (D.1 v + E.1 v) =
      (T (D.1 u) v + T u (D.1 v)) + (T (E.1 u) v + T u (E.1 v))
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' c D := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    change T (c • D.1 u) v + T u (c • D.1 v) = c * (T (D.1 u) v + T u (D.1 v))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

lemma delta_apply (T : F K d →ₗ[K] F K d →ₗ[K] K) (D : derOne K d) (u v : F K d) :
    delta T D u v = T (D.1 u) v + T u (D.1 v) := rfl

lemma derOne_degree {D : LieDerivation K (F K d) (F K d)} (hD : D ∈ derOne K d) {a : ℕ}
    {u : F K d} (hu : u ∈ deg K d a) : D u ∈ deg K d (a + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [deg_zero, Submodule.mem_bot] at hu
    simp [hu]
  have words : ∀ l : List (Fin d), l ≠ [] → D (word l) ∈ deg K d (l.length + 1) := by
    refine pos_induction (P := fun n u => D u ∈ deg K d (n + 1)) (fun i => hD i) ?_
    intro i n u _ hu ih
    rw [LieDerivation.apply_lie_eq_add]
    refine add_mem (lie_x_mem i ih) ?_
    rw [show n + 1 + 1 = 2 + n by omega]
    exact lie_mem (hD i) hu
  refine deg_induction (P := fun u => D u ∈ deg K d (a + 1)) (fun l hl => ?_) (by simp)
    (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun c p hp => by rw [map_smul]; exact Submodule.smul_mem _ c hp) hu
  have : l ≠ [] := by rintro rfl; simp at hl; omega
  exact hl ▸ words l this

lemma finrank_derOne_le : finrank K (derOne K d) ≤ d * finrank K (deg K d 2) := by
  let ev : derOne K d →ₗ[K] (Fin d → deg K d 2) :=
    { toFun := fun D i => ⟨D.1 (x i), D.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := fun D E e =>
    Subtype.ext (derivation_ext fun i => congrArg Subtype.val (congrFun e i))
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans_eq ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma isTopForm_add {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T)
    (hψ : IsHom (2 * m - 1) ψ) : IsTopForm m (T + ψ) where
  symm u v := by simp only [LinearMap.add_apply, hT.symm u v, hψ.symm u v]
  invariant u v w := by simp only [LinearMap.add_apply, hT.invariant u v w, hψ.invariant u v w]
  bounded hu hv hab := by
    simp only [LinearMap.add_apply, hT.degree hu hv (by omega), hψ.degree hu hv (by omega),
      add_zero]

lemma midNondeg_add {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hm : 1 ≤ m) (hn : MidNondeg m T)
    (hψ : IsHom (2 * m - 1) ψ) : MidNondeg m (T + ψ) := by
  intro u hu h0
  refine hn u hu fun v hv => ?_
  have := h0 v hv
  rwa [LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hv (by omega), add_zero] at this

/-- If `n(T + ψ)` is isometric to a graded algebra then `ψ` is the symmetric part of a
derivation. -/
theorem mem_range_delta [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m)
    {T ψ : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T) (hn : MidNondeg m T)
    (hψ : IsHom (2 * m - 1) ψ) (hΨ : IsDegForm m Ψ)
    (iso : Isometric hΨ.isInv (isTopForm_add hT hψ).toIsInv) :
    ψ ∈ LinearMap.range (delta T) := by
  set Φ := T + ψ with hΦ
  have top : IsTopForm m Φ := isTopForm_add hT hψ
  have nd : MidNondeg m Φ := midNondeg_add (by omega) hn hψ
  obtain ⟨f, hf⟩ := iso
  have lift : ∀ i : Fin d, ∃ w, qmk top.toIsInv w = f (qmk hΨ.isInv (x i)) :=
    fun i => qmk_surjective _ _
  choose w hw using lift
  let Θ : F K d →ₗ⁅K⁆ F K d := FreeLieAlgebra.lift K w
  have Θx : ∀ i, Θ (x i) = w i := fun i => FreeLieAlgebra.lift_of_apply _ _
  have comm : ∀ u, qmk top.toIsInv (Θ u) = f (qmk hΨ.isInv u) := by
    intro u
    have : (qmk top.toIsInv).comp Θ = f.toLieHom.comp (qmk hΨ.isInv) :=
      FreeLieAlgebra.hom_ext fun i => by
        change qmk top.toIsInv (Θ (x i)) = f (qmk hΨ.isInv (x i))
        rw [Θx, hw]
    exact LieHom.congr_fun this u
  have forms : ∀ u v, Φ (Θ u) (Θ v) = Ψ u v := by
    intro u v
    rw [← qform_mk top.toIsInv, comm, comm, hf, qform_mk]
  -- the linear part of `Θ`
  choose c hc using fun i : Fin d => exists_vec (w i)
  set g : (Fin d → K) →ₗ[K] (Fin d → K) := (Pi.basisFun K (Fin d)).constr K c with hg
  have gx : ∀ i : Fin d, g (Pi.single i 1) = c i := by
    intro i
    rw [hg, ← Pi.basisFun_apply, Basis.constr_basis]
  have Θvec : ∀ a : Fin d → K, Θ (vec a) - vec (g a) ∈ ge K d 2 := by
    intro a
    have : (Submodule.mkQ (ge K d 2)) ∘ₗ ((Θ : F K d →ₗ[K] F K d) ∘ₗ vec) =
        (Submodule.mkQ (ge K d 2)) ∘ₗ (vec ∘ₗ g) := by
      refine (Pi.basisFun K (Fin d)).ext fun i => ?_
      simp only [LinearMap.comp_apply, Pi.basisFun_apply, vec_single, gx]
      change Submodule.mkQ (ge K d 2) (Θ (x i)) = _
      rw [Θx]
      exact (Submodule.Quotient.eq _).2 (hc i)
    exact (Submodule.Quotient.eq _).1 (LinearMap.congr_fun this a)
  have Θge : ∀ a, ∀ u ∈ deg K d a, Θ u ∈ ge K d a := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    have Θ1 : ∀ i, Θ (x i) ∈ ge K d 1 := by
      intro i
      have h1 : Θ (x i) - vec (c i) ∈ ge K d 1 := by
        rw [Θx]
        exact ge_anti (by omega) (hc i)
      have := add_mem h1 (mem_ge le_rfl (vec_mem (c i)))
      rwa [sub_add_cancel] at this
    have words : ∀ l : List (Fin d), l ≠ [] → Θ (word l) ∈ ge K d l.length := by
      refine pos_induction (P := fun n u => Θ u ∈ ge K d n) Θ1 ?_
      intro i n u _ _ ih
      rw [LieHom.map_lie, Nat.add_comm]
      exact lie_ge (Θ1 i) ih
    refine deg_induction (P := fun u => Θ u ∈ ge K d a) (fun l hl => ?_) (by simp)
      (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
      (fun s p hp => by rw [map_smul]; exact Submodule.smul_mem _ s hp) hu
    have : l ≠ [] := by rintro rfl; simp at hl; omega
    exact hl ▸ words l this
  have gsurj : Function.Surjective g := by
    intro b
    obtain ⟨z, hz⟩ := f.surjective (qmk top.toIsInv (vec b))
    obtain ⟨p, rfl⟩ := qmk_surjective hΨ.isInv z
    obtain ⟨a, ha⟩ := exists_vec p
    refine ⟨a, ?_⟩
    have h1 : Φ (Θ p) = Φ (vec b) := (qmk_eq_qmk top.toIsInv _ _).1 ((comm p).trans hz)
    have h2 : Θ (p - vec a) ∈ ge K d 2 := by
      refine ge_induction (P := fun u => Θ u ∈ ge K d 2) (by simp)
        (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
        (fun n hn u hu => ge_anti hn (Θge n u hu)) ha
    have h3 : vec (g a - b) = (0 : F K d) := by
      refine top_no_kernel top.toIsInv nd hd 1 le_rfl (by omega) _ (vec_mem _) fun v hv => ?_
      have gv : v ∈ ge K d (2 * m - 1) := mem_ge le_rfl hv
      have z1 := top.eq_zero_ge (by omega) (Θvec a) gv
      have z2 := top.eq_zero_ge (by omega) h2 gv
      rw [map_sub, LinearMap.sub_apply] at z1
      rw [map_sub, map_sub, LinearMap.sub_apply, h1] at z2
      rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero, ← sub_eq_zero.1 z1,
        sub_eq_zero.1 z2]
    exact sub_eq_zero.1 (vec_injective (h3.trans (map_zero _).symm))
  have gbij : Function.Bijective g := ⟨LinearMap.injective_iff_surjective.2 gsurj, gsurj⟩
  let e := LinearEquiv.ofBijective g gbij
  -- normalise the linear part to the identity
  let Θ' := Θ.comp (lin e.symm.toLinearMap)
  have Θ'x : ∀ i, Θ' (x i) - x i ∈ ge K d 2 := by
    intro i
    have := Θvec (e.symm (Pi.single i 1))
    rw [show g (e.symm (Pi.single i 1)) = Pi.single i 1 from e.apply_symm_apply _,
      vec_single] at this
    change Θ (lin e.symm.toLinearMap (x i)) - x i ∈ ge K d 2
    rw [lin_x]
    exact this
  choose y ymem yz using fun i => ge_split (Θ'x i)
  obtain ⟨D, Dx⟩ := exists_derivation y
  have Dmem : D ∈ derOne K d := fun i => by rw [Dx]; exact ymem i
  have approx : ∀ a, ∀ u ∈ deg K d a, Θ' u - u - D u ∈ ge K d (a + 2) := by
    intro a u hu
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [deg_zero, Submodule.mem_bot] at hu
      simp [hu]
    have words : ∀ l : List (Fin d), l ≠ [] →
        Θ' (word l) - word l - D (word l) ∈ ge K d (l.length + 2) := by
      refine pos_induction (P := fun n u => Θ' u - u - D u ∈ ge K d (n + 2)) (fun i => ?_) ?_
      · rw [Dx]
        exact yz i
      · intro i n u _ hu ih
        set h := Θ' u - u - D u with hh
        set z := Θ' (x i) - x i - y i with hz
        have e1 : Θ' u = u + D u + h := by rw [hh]; abel
        have e2 : Θ' (x i) = x i + y i + z := by rw [hz]; abel
        have split : Θ' ⁅x i, u⁆ - ⁅x i, u⁆ - D ⁅x i, u⁆ =
            ⁅x i, h⁆ + ⁅y i, D u⁆ + ⁅y i, h⁆ + ⁅z, u⁆ + ⁅z, D u⁆ + ⁅z, h⁆ := by
          rw [LieHom.map_lie, LieDerivation.apply_lie_eq_add, Dx, e1, e2]
          simp only [add_lie, lie_add]
          abel
        have hx1 : x i ∈ ge K d 1 := mem_ge le_rfl (x_mem i)
        have hy2 : y i ∈ ge K d 2 := mem_ge le_rfl (ymem i)
        have hz3 : z ∈ ge K d 3 := yz i
        have hu1 : u ∈ ge K d n := mem_ge le_rfl hu
        have hDu : D u ∈ ge K d (n + 1) := mem_ge le_rfl (derOne_degree Dmem hu)
        rw [split]
        refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
        · exact ge_anti (by omega) (lie_ge hx1 ih)
        · exact ge_anti (by omega) (lie_ge hy2 hDu)
        · exact ge_anti (by omega) (lie_ge hy2 ih)
        · exact ge_anti (by omega) (lie_ge hz3 hu1)
        · exact ge_anti (by omega) (lie_ge hz3 hDu)
        · exact ge_anti (by omega) (lie_ge hz3 ih)
    refine deg_induction (P := fun u => Θ' u - u - D u ∈ ge K d (a + 2)) (fun l hl => ?_)
      (by simp) ?_ ?_ hu
    · have : l ≠ [] := by rintro rfl; simp at hl; omega
      exact hl ▸ words l this
    · intro p q hp hq
      have := add_mem hp hq
      rwa [show Θ' (p + q) - (p + q) - D (p + q) = (Θ' p - p - D p) + (Θ' q - q - D q) by
        rw [map_add, map_add]; abel]
    · intro s p hp
      rw [map_smul, map_smul, ← smul_sub, ← smul_sub]
      exact Submodule.smul_mem _ s hp
  have key : ∀ a b, a + b = 2 * m - 1 → ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ψ u v + (T (D u) v + T u (D v)) = 0 := by
    intro a b hab u hu v hv
    have hDu := derOne_degree Dmem hu
    have hDv := derOne_degree Dmem hv
    have h0 : Φ (Θ' u) (Θ' v) = 0 := by
      change Φ (Θ (lin e.symm.toLinearMap u)) (Θ (lin e.symm.toLinearMap v)) = 0
      rw [forms]
      exact hΨ.degree (lin_mem _ hu) (lin_mem _ hv) (by omega)
    set h := Θ' u - u - D u with hh
    set k := Θ' v - v - D v with hk
    have e1 : Θ' u = u + D u + h := by rw [hh]; abel
    have e2 : Θ' v = v + D v + k := by rw [hk]; abel
    have hh' : h ∈ ge K d (a + 2) := approx a u hu
    have hk' : k ∈ ge K d (b + 2) := approx b v hv
    have gu : u ∈ ge K d a := mem_ge le_rfl hu
    have gv : v ∈ ge K d b := mem_ge le_rfl hv
    have gDu : D u ∈ ge K d (a + 1) := mem_ge le_rfl hDu
    have gDv : D v ∈ ge K d (b + 1) := mem_ge le_rfl hDv
    have z1 := top.eq_zero_ge (by omega) gu hk'
    have z2 := top.eq_zero_ge (by omega) gDu gDv
    have z3 := top.eq_zero_ge (by omega) gDu hk'
    have z4 := top.eq_zero_ge (by omega) hh' gv
    have z5 := top.eq_zero_ge (by omega) hh' gDv
    have z6 := top.eq_zero_ge (by omega) hh' hk'
    rw [e1, e2] at h0
    simp only [map_add, LinearMap.add_apply, z1, z2, z3, z4, z5, z6, add_zero] at h0
    have t1 : Φ u v = ψ u v := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hT.degree hu hv (by omega), zero_add]
    have t2 : Φ (D u) v = T (D u) v := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hψ.degree hDu hv (by omega), add_zero]
    have t3 : Φ u (D v) = T u (D v) := by
      rw [hΦ, LinearMap.add_apply, LinearMap.add_apply, hψ.degree hu hDv (by omega), add_zero]
    rw [t1, t2, t3] at h0
    linear_combination h0
  have all : ∀ a b, ∀ u ∈ deg K d a, ∀ v ∈ deg K d b,
      ψ u v + (T (D u) v + T u (D v)) = 0 := by
    intro a b u hu v hv
    by_cases hab : a + b = 2 * m - 1
    · exact key a b hab u hu v hv
    rw [hψ.degree hu hv hab, hT.degree (derOne_degree Dmem hu) hv (by omega),
      hT.degree hu (derOne_degree Dmem hv) (by omega), add_zero, add_zero]
  refine ⟨-⟨D, Dmem⟩, ?_⟩
  rw [map_neg]
  refine neg_eq_of_add_eq_zero_left (LinearMap.ext fun u => LinearMap.ext fun v => ?_)
  change ψ u v + (T (D u) v + T u (D v)) = 0
  refine free_induction (P := fun u => ψ u v + (T (D u) v + T u (D v)) = 0) (by simp)
    (fun p q hp hq => ?_) (fun a u hu => ?_) u
  · simp only [map_add, LinearMap.add_apply]
    linear_combination hp + hq
  refine free_induction (P := fun v => ψ u v + (T (D u) v + T u (D v)) = 0) (by simp)
    (fun p q hp hq => ?_) (fun b v hv => all a b u hu v hv) v
  simp only [map_add]
  linear_combination hp + hq

/-- **Obstruction.** If `W` is a space of invariant forms of degree `2m - 1` with
`dim W > d · dim F₂`, then some algebra of maximal dimension is not isometric to a graded one. -/
theorem exists_not_graded [CharZero K] (hd : 2 ≤ d) (hm : 2 ≤ m)
    {T : F K d →ₗ[K] F K d →ₗ[K] K} (hT : IsDegForm m T) (hn : MidNondeg m T)
    (W : Submodule K (F K d →ₗ[K] F K d →ₗ[K] K)) (hW : ∀ ψ ∈ W, IsHom (2 * m - 1) ψ)
    (hdim : d * finrank K (deg K d 2) < finrank K W) :
    ∃ ψ ∈ W, ∃ hψ : IsHom (2 * m - 1) ψ,
      ∀ (Ψ : F K d →ₗ[K] F K d →ₗ[K] K) (hΨ : IsDegForm m Ψ),
        ¬ Isometric hΨ.isInv (isTopForm_add hT hψ).toIsInv := by
  have : FiniteDimensional K (derOne K d) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun D i => (⟨D.1 (x i), D.2 i⟩ : deg K d 2)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : derOne K d →ₗ[K] (Fin d → deg K d 2)) fun D E e => ?_
    exact Subtype.ext (derivation_ext fun i => congrArg Subtype.val (congrFun e i))
  have : ¬ W ≤ LinearMap.range (delta (K := K) (d := d) T) := by
    intro h
    have h1 := Submodule.finrank_mono h
    have h2 := LinearMap.finrank_range_le (delta (K := K) (d := d) T)
    have h3 := finrank_derOne_le (K := K) (d := d)
    omega
  obtain ⟨ψ, hψW, hψ⟩ := not_le_iff_exists_mem_notMem.1 this
  exact ⟨ψ, hψW, hW ψ hψW, fun Ψ hΨ iso =>
    hψ (mem_range_delta hd hm hT hn (hW ψ hψW) hΨ iso)⟩

end MaximalQuadratic

end
