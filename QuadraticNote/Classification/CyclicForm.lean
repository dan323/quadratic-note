import QuadraticNote.Invariants.Determinant

/-!
# Forms from cyclic functionals on words

A function on words which is invariant under rotation and supported on length `2m` gives a form of
degree `2m` (`isDegForm_cycForm`). These are the explicit forms used in the small cases.
-/

open LieModule Module MonoidAlgebra

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d m : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- The linear functional on the tensor algebra with value `φ w` on the word `w`. -/
def tau (φ : List (Fin d) → K) : T K d →ₗ[K] K :=
  Finsupp.linearCombination K (fun w : FreeMonoid (Fin d) => φ w.toList) ∘ₗ
    (coeffLinearEquiv K).toLinearMap

lemma tau_single (φ : List (Fin d) → K) (w : FreeMonoid (Fin d)) (c : K) :
    tau φ (single w c) = c * φ w.toList := by
  simp [tau]

lemma tau_apply (φ : List (Fin d) → K) (f : T K d) :
    tau φ f = ∑ w ∈ f.coeff.support, f.coeff w * φ w.toList := by
  rw [tau, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  rfl

/-- `u, v ↦ φ (u v)`. -/
def cycForm (φ : List (Fin d) → K) : F K d →ₗ[K] F K d →ₗ[K] K :=
  ((LinearMap.mul K (T K d)).compr₂ (tau φ)).compl₁₂ (α (K := K) (d := d)).toLinearMap
    (α (K := K) (d := d)).toLinearMap

lemma cycForm_apply (φ : List (Fin d) → K) (u v : F K d) : cycForm φ u v = tau φ (α u * α v) := rfl

/-- A rotation invariant functional is a trace. -/
lemma tau_mul_comm (φ : List (Fin d) → K) (hφ : ∀ a b, φ (a ++ b) = φ (b ++ a)) (f g : T K d) :
    tau φ (f * g) = tau φ (g * f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_mul, mul_add, map_add, map_add, hp, hq]
  | single a c =>
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [add_mul, mul_add, map_add, map_add, hp, hq]
    | single b e =>
      rw [single_mul_single, single_mul_single, tau_single, tau_single, FreeMonoid.toList_mul,
        FreeMonoid.toList_mul, hφ, mul_comm c]

/-- A rotation invariant function supported on length `k` gives a form of degree `k`. -/
lemma isHom_cycForm {k : ℕ} (φ : List (Fin d) → K) (hφ : ∀ a b, φ (a ++ b) = φ (b ++ a))
    (h0 : ∀ l, l.length ≠ k → φ l = 0) : IsHom k (cycForm φ) where
  symm u v := tau_mul_comm φ hφ _ _
  invariant u v w := by
    simp only [cycForm_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc (α v),
      tau_mul_comm φ hφ (α v), mul_assoc]
  degree {a b u v} hu hv hab := by
    rw [cycForm_apply, tau_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [h0, mul_zero]
    intro hl
    classical
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ hw)
    refine hab ?_
    have la : p.toList.length = a := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hp (α_homogeneous hu p.toList hne)
    have lb : q.toList.length = b := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hq (α_homogeneous hv q.toList hne)
    rw [← la, ← lb, ← hl, FreeMonoid.toList_mul, List.length_append]

/-- The case `k = 2m`. -/
lemma isDegForm_cycForm (φ : List (Fin d) → K) (hφ : ∀ a b, φ (a ++ b) = φ (b ++ a))
    (h0 : ∀ l, l.length ≠ 2 * m → φ l = 0) : IsDegForm m (cycForm φ) :=
  have h := isHom_cycForm φ hφ h0
  { symm := h.symm, invariant := h.invariant, degree := h.degree }

/-- The indicator of the rotations of `w`. -/
def cyc (w l : List (Fin d)) : K := if l.IsRotated w then 1 else 0

/-- The indicator of the rotations of a word is rotation invariant. -/
lemma cyc_comm (w a b : List (Fin d)) : (cyc w (a ++ b) : K) = cyc w (b ++ a) := by
  unfold cyc
  refine if_congr ?_ rfl rfl
  exact ⟨fun h => (List.isRotated_append.trans h), fun h => (List.isRotated_append.trans h)⟩

lemma cyc_length {w l : List (Fin d)} (h : l.length ≠ w.length) : (cyc w l : K) = 0 :=
  ite_eq_right fun r => h r.perm.length_eq

/-- A linear combination of indicators of words of length `2m` gives a form of degree `2m`. -/
lemma isDegForm_cyc {ι : Type*} [Fintype ι] (c : ι → K) (w : ι → List (Fin d))
    (hw : ∀ i, (w i).length = 2 * m) :
    IsDegForm m (cycForm fun l => ∑ i, c i * cyc (w i) l) :=
  isDegForm_cycForm _
    (fun a b => Finset.sum_congr rfl fun i _ => by rw [cyc_comm])
    (fun l hl => Finset.sum_eq_zero fun i _ => by rw [cyc_length (by rwa [hw i]), mul_zero])

/-! ### Bases of the middle degree -/

variable {n : ℕ}

/-- The word `w i` as an element of the degree `m` part. -/
def wordElt (w : Fin n → List (Fin d)) (hw : ∀ i, (w i).length = m) (i : Fin n) : deg K d m :=
  ⟨word (w i), hw i ▸ word_mem (w i)⟩

/-- Words which span the degree `m` part, and on which some form of degree `2m` has Gram matrix
`1`, form a basis. -/
lemma exists_basis_of_words (w : Fin n → List (Fin d)) (hw : ∀ i, (w i).length = m)
    (span : ∀ l : List (Fin d), l.length = m →
      (word l : F K d) ∈ Submodule.span K (Set.range fun i => (word (w i) : F K d)))
    (surj : ∀ S : Matrix (Fin n) (Fin n) K, S.IsSymm → ∃ Φ : F K d →ₗ[K] F K d →ₗ[K] K,
      IsDegForm m Φ ∧ ∀ i j, Φ (word (w i)) (word (w j)) = S i j) :
    ∃ b : Basis (Fin n) K (deg K d m), ∀ i, (b i : F K d) = word (w i) := by
  have li : LinearIndependent K (wordElt (K := K) w hw) := by
    obtain ⟨Φ, -, hΦ⟩ := surj 1 Matrix.isSymm_one
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (fun u : deg K d m => Φ (u : F K d) (word (w i))) hc
    simpa [wordElt, hΦ, Matrix.one_apply] using h
  have sp : ⊤ ≤ Submodule.span K (Set.range (wordElt (K := K) w hw)) := by
    intro u _
    have hle : deg K d m ≤ Submodule.span K (Set.range fun i => (word (w i) : F K d)) := by
      rw [deg, Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact span l hl
    have hmap : Submodule.map (deg K d m).subtype
        (Submodule.span K (Set.range (wordElt (K := K) w hw))) =
        Submodule.span K (Set.range fun i => (word (w i) : F K d)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have := hle u.2
    rw [← hmap] at this
    obtain ⟨v, hv, e⟩ := this
    rwa [← Subtype.ext e]
  exact ⟨Basis.mk li sp, fun i => by rw [Basis.mk_apply]; rfl⟩

/-- If every symmetric matrix is a Gram matrix on the basis `b`, every symmetric form on the middle
degree is the middle block of a form of degree `2m`. -/
lemma exists_form_of_surj {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K (deg K d m))
    (surj : ∀ S : Matrix ι ι K, S.IsSymm → ∃ Φ : F K d →ₗ[K] F K d →ₗ[K] K,
      IsDegForm m Φ ∧ ∀ i j, Φ (b i) (b j) = S i j)
    (β : LinearMap.BilinForm K (deg K d m)) (hβ : ∀ u v, β u v = β v u) :
    ∃ Φ : F K d →ₗ[K] F K d →ₗ[K] K, IsDegForm m Φ ∧ ∀ u v : deg K d m, Φ u v = β u v := by
  obtain ⟨Φ, h, e⟩ := surj (Matrix.of fun i j => β (b i) (b j))
    (Matrix.IsSymm.ext fun i j => hβ _ _)
  refine ⟨Φ, h, fun u v => ?_⟩
  have : Φ.compl₁₂ (deg K d m).subtype (deg K d m).subtype = β :=
    LinearMap.BilinForm.ext_basis b fun i j => e i j
  exact LinearMap.congr_fun (LinearMap.congr_fun this u) v

end MaximalQuadratic

end
