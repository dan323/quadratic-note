import QuadraticNote.FreeLie.Grading

/-!
# The free Lie algebra inside the tensor algebra

`α : F K d → T K d` sends brackets to commutators. The Dynkin–Specht–Wever identity `D_α` shows
that it is injective on each positive degree in characteristic zero. As a consequence no nonzero
homogeneous element commutes with all generators (`eq_zero_of_central`).
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

section Free

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

open MonoidAlgebra

/-! ### The image in the tensor algebra -/

/-- The `i`-th letter in the tensor algebra. -/
def t (i : Fin d) : T K d := single (FreeMonoid.of i) 1

/-- The Lie homomorphism into the tensor algebra sending generators to letters. -/
noncomputable def α : F K d →ₗ⁅K⁆ T K d := FreeLieAlgebra.lift K t

lemma α_x (i : Fin d) : α (x i : F K d) = t i := FreeLieAlgebra.lift_of_apply _ _

lemma α_lie_x (i : Fin d) (u : F K d) : α ⁅x i, u⁆ = t i * α u - α u * t i := by
  rw [LieHom.map_lie, α_x, LieRing.of_associative_ring_bracket]

lemma t_mul_apply_cons (f : T K d) (i j : Fin d) (a : List (Fin d)) :
    (t i * f).coeff (FreeMonoid.ofList (j :: a)) =
      if j = i then f.coeff (FreeMonoid.ofList a) else 0 := by
  split_ifs with h
  · subst h
    rw [t, show FreeMonoid.ofList (j :: a) = FreeMonoid.of j * FreeMonoid.ofList a from rfl,
      coeff_single_mul_mul, one_mul]
  · refine coeff_single_mul_of_forall_mul_ne _ _ fun b hb => ?_
    exact h (List.cons.inj (congrArg FreeMonoid.toList hb)).1.symm

lemma mul_t_apply_append (f : T K d) (i j : Fin d) (a : List (Fin d)) :
    (f * t i).coeff (FreeMonoid.ofList (a ++ [j])) =
      if j = i then f.coeff (FreeMonoid.ofList a) else 0 := by
  split_ifs with h
  · subst h
    rw [t, show FreeMonoid.ofList (a ++ [j]) = FreeMonoid.ofList a * FreeMonoid.of j from rfl,
      coeff_mul_single_mul, mul_one]
  · refine coeff_mul_single_of_forall_mul_ne _ _ fun b hb => ?_
    have := congrArg (fun w => (FreeMonoid.toList w).getLast?) hb
    simp [FreeMonoid.toList_mul] at this
    exact h this.symm

lemma t_mul_apply_nil (f : T K d) (i : Fin d) : (t i * f).coeff 1 = 0 := by
  refine coeff_single_mul_of_forall_mul_ne _ _ fun b hb => ?_
  simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hb

lemma mul_t_apply_nil (f : T K d) (i : Fin d) : (f * t i).coeff 1 = 0 := by
  refine coeff_mul_single_of_forall_mul_ne _ _ fun b hb => ?_
  simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hb

/-- `α u` is homogeneous of degree `n` for `u` in `deg n`. -/
lemma α_homogeneous {n : ℕ} {u : F K d} (hu : u ∈ deg K d n) (a : List (Fin d))
    (ha : a.length ≠ n) : (α u).coeff (FreeMonoid.ofList a) = 0 := by
  have key : ∀ l : List (Fin d), l ≠ [] → ∀ a : List (Fin d), a.length ≠ l.length →
      (α (word l : F K d)).coeff (FreeMonoid.ofList a) = 0 := by
    refine pos_induction (P := fun n u => ∀ a : List (Fin d), a.length ≠ n →
      (α u).coeff (FreeMonoid.ofList a) = 0) (fun i a ha => ?_) ?_
    · rw [α_x, t, coeff_single, Finsupp.single_eq_of_ne]
      intro h
      apply ha
      rw [show a = [i] from congrArg FreeMonoid.toList h]
      rfl
    · intro i n u _ _ ih a ha
      rw [α_lie_x, coeff_sub, sub_apply]
      have e1 : (t i * α u).coeff (FreeMonoid.ofList a) = 0 := by
        cases a with
        | nil => exact t_mul_apply_nil _ _
        | cons j a =>
          rw [t_mul_apply_cons, ih a (by simpa using ha), ite_self]
      have e2 : (α u * t i).coeff (FreeMonoid.ofList a) = 0 := by
        rcases List.eq_nil_or_concat a with rfl | ⟨a, j, rfl⟩
        · exact mul_t_apply_nil _ _
        · rw [List.concat_eq_append, mul_t_apply_append, ih a (by simpa using ha), ite_self]
      rw [e1, e2, sub_zero]
  refine deg_induction (P := fun u => (α u).coeff (FreeMonoid.ofList a) = 0) (fun l hl => ?_)
    (by simp) (fun p q hp hq => by simp [hp, hq]) (fun c p hp => by simp [hp]) hu
  rcases eq_or_ne l [] with rfl | h
  · simp [wrd]
  · exact key l h a (hl ▸ ha)

/-! ### Dynkin–Specht–Wever -/

/-- The linear map sending a word to its right normed bracket. -/
noncomputable def D : T K d →ₗ[K] F K d :=
  Finsupp.linearCombination K (fun w : FreeMonoid (Fin d) => word w.toList) ∘ₗ
    (coeffLinearEquiv K).toLinearMap

lemma D_single (w : FreeMonoid (Fin d)) (c : K) : D (single w c) = c • word w.toList := by
  simp [D]

/-- The action of the tensor algebra on the free Lie algebra through `ad`. -/
noncomputable def θ : T K d →ₐ[K] Module.End K (F K d) :=
  MonoidAlgebra.lift K (Module.End K (F K d)) (FreeMonoid (Fin d))
    (FreeMonoid.lift fun i => LieAlgebra.ad K (F K d) (x i))

lemma θ_t (i : Fin d) : θ (t i : T K d) = LieAlgebra.ad K (F K d) (x i) := by
  simp [θ, t]

lemma θ_α (u : F K d) : θ (α u) = LieAlgebra.ad K (F K d) u := by
  have : (θ.toLieHom.comp α : F K d →ₗ⁅K⁆ Module.End K (F K d)) = LieAlgebra.ad K (F K d) :=
    FreeLieAlgebra.hom_ext fun i => by
      change θ (α (x i)) = LieAlgebra.ad K (F K d) (x i)
      rw [α_x, θ_t]
  exact LieHom.congr_fun this u

lemma D_t_mul (i : Fin d) (g : T K d) (hg : g.coeff 1 = 0) : D (t i * g) = ⁅x i, D g⁆ := by
  have : ∀ g : T K d, D (t i * g) = ⁅x i, D g⁆ + g.coeff 1 • x i := by
    intro g
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [mul_add, map_add, map_add, hp, hq, lie_add, coeff_add, add_apply, add_smul]
      abel
    | single w c =>
      rw [t, single_mul_single, one_mul, D_single, D_single, coeff_single]
      rcases eq_or_ne w 1 with rfl | hw
      · simp [wrd]
      · rw [Finsupp.single_eq_of_ne hw.symm, zero_smul, add_zero, lie_smul,
          show (FreeMonoid.of i * w).toList = i :: w.toList from rfl, word_cons]
        exact fun h => hw (by simpa using congrArg FreeMonoid.ofList h)
  rw [this g, hg, zero_smul, add_zero]

/-- `D` is a map of modules over the tensor algebra, on words of positive length. -/
lemma D_mul (f g : T K d) (hg : g.coeff 1 = 0) : D (f * g) = θ f (D g) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, LinearMap.add_apply]
  | single w c =>
    have key : ∀ l : List (Fin d), ∀ g : T K d, g.coeff 1 = 0 →
        D (single (FreeMonoid.ofList l) 1 * g) = θ (single (FreeMonoid.ofList l) 1) (D g) := by
      intro l
      induction l with
      | nil =>
        intro g _
        simp [← one_def]
      | cons i l ih =>
        intro g hg
        have hsplit : (single (FreeMonoid.ofList (i :: l)) 1 : T K d) =
            t i * single (FreeMonoid.ofList l) 1 := by
          rw [t, single_mul_single, one_mul]; rfl
        have h0 : (single (FreeMonoid.ofList l) 1 * g : T K d).coeff 1 = 0 := by
          rcases eq_or_ne l [] with rfl | hl
          · simpa [← one_def] using hg
          · rw [MonoidAlgebra.coeff_single_mul_of_forall_mul_ne]
            intro b hb
            have := congrArg FreeMonoid.toList hb
            simp [FreeMonoid.toList_mul, hl] at this
        rw [hsplit, mul_assoc, D_t_mul _ _ h0, ih g hg, map_mul θ, θ_t]
        rfl
    have hc : (single w c : T K d) = c • single (FreeMonoid.ofList w.toList) 1 := by
      simp [smul_single]
    rw [hc, smul_mul_assoc, map_smul, map_smul, key _ g hg, LinearMap.smul_apply]

lemma α_coeff_one {n : ℕ} (hn : 1 ≤ n) {u : F K d} (hu : u ∈ deg K d n) : (α u).coeff 1 = 0 :=
  α_homogeneous hu [] (by simp; omega)

/-- **Dynkin–Specht–Wever**: `D (α u) = n u` for `u` of degree `n`. -/
theorem D_α {n : ℕ} (hn : 1 ≤ n) {u : F K d} (hu : u ∈ deg K d n) : D (α u) = (n : K) • u := by
  have key : ∀ l : List (Fin d), l ≠ [] → D (α (word l : F K d)) = (l.length : K) • word l := by
    refine pos_induction (P := fun n u => D (α u) = (n : K) • u) (fun i => ?_) ?_
    · rw [α_x, t, D_single]; simp [wrd]
    · intro i n u h1 hu ih
      rw [α_lie_x, map_sub, D_mul _ _ (α_coeff_one h1 hu),
        D_mul _ _ (by rw [← α_x]; exact α_coeff_one le_rfl (x_mem i)), θ_t, θ_α, ih, t, D_single]
      simp only [one_smul, FreeMonoid.toList_of, wrd, LieAlgebra.ad_apply, lie_smul]
      rw [← lie_skew u (x i), Nat.cast_succ, add_smul, one_smul, sub_neg_eq_add]
  refine deg_induction (P := fun u => D (α u) = (n : K) • u) (fun l hl => ?_) (by simp)
    (fun p q hp hq => by simp [hp, hq, smul_add])
    (fun c p hp => by simp [hp, smul_comm c]) hu
  have : l ≠ [] := by rintro rfl; simp at hl; omega
  rw [← hl]; exact key l this

/-- `α` is injective on each positive degree. -/
theorem eq_zero_of_α [CharZero K] {n : ℕ} (hn : 1 ≤ n) {u : F K d} (hu : u ∈ deg K d n)
    (h : α u = 0) : u = 0 := by
  have := D_α hn hu
  rw [h, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- No homogeneous element of positive degree commutes with all generators. -/
theorem eq_zero_of_central [CharZero K] (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) {u : F K d}
    (hu : u ∈ deg K d n) (h : ∀ i : Fin d, ⁅x i, u⁆ = 0) : u = 0 := by
  refine eq_zero_of_α hn hu (MonoidAlgebra.ext (Finsupp.ext fun w => ?_))
  obtain ⟨a, rfl⟩ : ∃ a, w = FreeMonoid.ofList a := ⟨w.toList, rfl⟩
  simp only [coeff_zero, zero_apply]
  by_cases ha : a.length = n
  swap
  · exact α_homogeneous hu a ha
  obtain ⟨b, l, rfl⟩ : ∃ b l, a = b ++ [l] := by
    rcases List.eq_nil_or_concat a with rfl | ⟨b, l, rfl⟩
    · simp at ha; omega
    · exact ⟨b, l, by simp⟩
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne l
  have e := congrArg (fun f : T K d => f.coeff (FreeMonoid.ofList (j :: (b ++ [l])))) (α_lie_x j u)
  simp only [h j, map_zero, coeff_zero, zero_apply, coeff_sub, sub_apply] at e
  rw [t_mul_apply_cons, ite_eq_left rfl, ← List.cons_append, mul_t_apply_append, ite_eq_right hj.symm,
    sub_zero] at e
  exact e.symm

end Free

end MaximalQuadratic

end
