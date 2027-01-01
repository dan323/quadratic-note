module

public import Mathlib

/-!
# The grading of the free Lie algebra

`F K d` is the free Lie algebra on `d` generators and `deg K d n` its part of degree `n`, spanned by
the right normed brackets `wrd K l` of the words `l` of length `n`. `deg_induction` and
`pos_induction` are the induction principles used throughout.
-/

open LieModule Module

@[expose] public noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

section Free

variable (K : Type*) [Field K] (d : ℕ)

/-- The free Lie algebra on `d` generators. -/
abbrev F := FreeLieAlgebra K (Fin d)

/-- The tensor algebra on `d` letters, as the monoid algebra of the free monoid. -/
abbrev T := MonoidAlgebra K (FreeMonoid (Fin d))

variable {K d}

variable (K) in
/-- The `i`-th generator of the free Lie algebra. -/
def gen (i : Fin d) : F K d := FreeLieAlgebra.of K i

local notation "x" => gen K

variable (K) in
/-- Right normed bracket of a word. -/
def wrd : List (Fin d) → F K d
  | [] => 0
  | [i] => x i
  | i :: j :: l => ⁅x i, wrd (j :: l)⁆

local notation "word" => wrd K

lemma word_cons (i : Fin d) {l : List (Fin d)} (hl : l ≠ []) :
    (word (i :: l) : F K d) = ⁅x i, word l⁆ := by
  cases l with
  | nil => exact absurd rfl hl
  | cons j l => rfl

variable (K d) in
/-- The part of degree `n`: the span of the brackets of words of length `n`. -/
def deg (n : ℕ) : Submodule K (F K d) :=
  Submodule.span K (word '' {l : List (Fin d) | l.length = n})

instance (n : ℕ) : FiniteDimensional K (deg K d n) :=
  FiniteDimensional.span_of_finite K ((List.finite_length_eq (Fin d) n).image _)

lemma word_mem (l : List (Fin d)) : (word l : F K d) ∈ deg K d l.length :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

/-- Induction over the homogeneous component of degree `n`. -/
lemma deg_induction {n : ℕ} {P : F K d → Prop} (hw : ∀ l : List (Fin d), l.length = n → P (word l))
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : K) a, P a → P (c • a))
    {u : F K d} (hu : u ∈ deg K d n) : P u := by
  induction hu using Submodule.span_induction with
  | mem _ h => obtain ⟨l, hl, rfl⟩ := h; exact hw l hl
  | zero => exact h0
  | add a b _ _ h h' => exact ha a b h h'
  | smul c a _ h => exact hs c a h

/-- Induction over words of positive length. -/
lemma pos_induction {P : ℕ → F K d → Prop} (h1 : ∀ i, P 1 (x i))
    (hs : ∀ (i : Fin d) n (u : F K d), 1 ≤ n → u ∈ deg K d n → P n u → P (n + 1) ⁅x i, u⁆) :
    ∀ l : List (Fin d), l ≠ [] → P l.length (word l) := by
  intro l
  induction l with
  | nil => exact fun h => absurd rfl h
  | cons i l ih =>
    intro _
    cases l with
    | nil => exact h1 i
    | cons j l =>
      exact hs i _ _ (by simp) (word_mem _) (ih (by simp))

lemma deg_zero : deg K d 0 = ⊥ := by
  rw [deg, Submodule.span_eq_bot]
  rintro _ ⟨l, hl, rfl⟩
  rw [List.length_eq_zero_iff.1 hl, wrd]

lemma lie_x_mem {n : ℕ} (i : Fin d) {u : F K d} (hu : u ∈ deg K d n) :
    ⁅x i, u⁆ ∈ deg K d (n + 1) := by
  refine deg_induction (P := fun u => ⁅x i, u⁆ ∈ deg K d (n + 1)) (fun l hl => ?_) (by simp)
    (fun a b ha hb => by rw [lie_add]; exact add_mem ha hb)
    (fun c a ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hu
  cases l with
  | nil => simp [wrd]
  | cons j l =>
    rw [← word_cons i (List.cons_ne_nil j l)]
    simpa [hl] using word_mem (K := K) (i :: j :: l)

lemma x_mem (i : Fin d) : (x i : F K d) ∈ deg K d 1 := word_mem [i]

/-- The bracket adds degrees. -/
lemma lie_mem {a b : ℕ} {u v : F K d} (hu : u ∈ deg K d a) (hv : v ∈ deg K d b) :
    ⁅u, v⁆ ∈ deg K d (a + b) := by
  have key : ∀ l : List (Fin d), l ≠ [] → ∀ b, ∀ v ∈ deg K d b,
      ⁅(word l : F K d), v⁆ ∈ deg K d (l.length + b) := by
    refine pos_induction (P := fun a u => ∀ b, ∀ v ∈ deg K d b, ⁅u, v⁆ ∈ deg K d (a + b))
      (fun i b v hv => by rw [Nat.add_comm]; exact lie_x_mem i hv) ?_
    intro i n u _ _ ih b v hv
    rw [lie_lie]
    refine sub_mem ?_ ?_
    · rw [show n + 1 + b = n + b + 1 by omega]; exact lie_x_mem i (ih b v hv)
    · rw [show n + 1 + b = n + (b + 1) by omega]; exact ih _ _ (lie_x_mem i hv)
  refine deg_induction (P := fun u => ⁅u, v⁆ ∈ deg K d (a + b)) (fun l hl => ?_) (by simp)
    (fun p q hp hq => by rw [add_lie]; exact add_mem hp hq)
    (fun c p hp => by rw [smul_lie]; exact Submodule.smul_mem _ c hp) hu
  rcases eq_or_ne l [] with rfl | h
  · simp [wrd]
  · exact hl ▸ key l h b v hv

/-- A subalgebra containing the generators is everything. -/
lemma mem_of_generators (S : LieSubalgebra K (F K d)) (h : ∀ i, x i ∈ S) (u : F K d) : u ∈ S := by
  let g : F K d →ₗ⁅K⁆ S := FreeLieAlgebra.lift K fun i => ⟨x i, h i⟩
  have : S.incl.comp g = LieHom.id := FreeLieAlgebra.hom_ext fun i => by
    change ((g (FreeLieAlgebra.of K i)) : F K d) = FreeLieAlgebra.of K i
    rw [FreeLieAlgebra.lift_of_apply]
    rfl
  have h2 : ((g u : S) : F K d) = u := LieHom.congr_fun this u
  exact h2 ▸ (g u).2

lemma lie_iSup {u v : F K d} (hu : u ∈ ⨆ n, deg K d n) (hv : v ∈ ⨆ n, deg K d n) :
    ⁅u, v⁆ ∈ ⨆ n, deg K d n := by
  induction hu using Submodule.iSup_induction' with
  | mem a u hu =>
    induction hv using Submodule.iSup_induction' with
    | mem b v hv => exact Submodule.mem_iSup_of_mem _ (lie_mem hu hv)
    | zero => rw [lie_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [lie_add]; exact add_mem hp hq
  | zero => rw [zero_lie]; exact zero_mem _
  | add p q _ _ hp hq => rw [add_lie]; exact add_mem hp hq

/-- The degrees span the free Lie algebra. -/
lemma iSup_deg : ⨆ n, deg K d n = ⊤ := by
  let S : LieSubalgebra K (F K d) :=
    { toSubmodule := ⨆ n, deg K d n
      lie_mem' := fun hu hv => lie_iSup hu hv }
  refine eq_top_iff.2 fun u _ => mem_of_generators S (fun i => ?_) u
  exact Submodule.mem_iSup_of_mem 1 (x_mem i)

/-- A property closed under sums that holds on every degree holds everywhere. -/
lemma free_induction {P : F K d → Prop} (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b))
    (hd : ∀ n, ∀ u ∈ deg K d n, P u) (u : F K d) : P u := by
  have hu : u ∈ ⨆ n, deg K d n := by rw [iSup_deg]; trivial
  induction hu using Submodule.iSup_induction' with
  | mem n u hu => exact hd n u hu
  | zero => exact h0
  | add a b _ _ h h' => exact ha a b h h'

end Free

end MaximalQuadratic

end
