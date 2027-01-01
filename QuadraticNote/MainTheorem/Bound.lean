import QuadraticNote.MainTheorem.Orthogonality
import QuadraticNote.FreeLie.Grading

/-!
# Part (a): the bound

A quadratic Lie algebra with `d` generators and index at most `2m - 1` has dimension at most
`w_m + 2 (w_1 + ⋯ + w_{m-1})`, where `w_i = dim (deg K d i)`. See `bound`.
-/

open LieModule Module

noncomputable section

namespace MaximalQuadratic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {d : ℕ}

local notation "x" => gen K
local notation "word" => wrd K

/-- In a quotient of the free algebra, `C^{k+1}` comes from the degrees `> k`. -/
lemma lcs_le_map {L : Type*} [LieRing L] [LieAlgebra K L] (π : F K d →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) (k : ℕ) :
    (lowerCentralSeries K L L k).toSubmodule ≤
      (⨆ n, ⨆ (_ : k < n), deg K d n).map π.toLinearMap := by
  induction k with
  | zero =>
    intro y _
    obtain ⟨u, rfl⟩ := hπ y
    refine Submodule.mem_map_of_mem ?_
    have : (⨆ n, deg K d n) ≤ ⨆ n, ⨆ (_ : 0 < n), deg K d n := by
      refine iSup_le fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rw [deg_zero]; exact bot_le
      · exact le_iSup₂ (f := fun n (_ : 0 < n) => deg K d n) n h
    rw [iSup_deg] at this
    exact this Submodule.mem_top
  | succ k ih =>
    rw [lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨y, -, z, hz, rfl⟩
    obtain ⟨u, rfl⟩ := hπ y
    obtain ⟨v, hv, rfl⟩ := ih hz
    refine ⟨⁅u, v⁆, ?_, by simp⟩
    have key : ∀ u ∈ ⨆ n, deg K d n, ∀ v ∈ ⨆ n, ⨆ (_ : k < n), deg K d n,
        ⁅u, v⁆ ∈ ⨆ n, ⨆ (_ : k + 1 < n), deg K d n := by
      intro u hu v hv
      induction hu using Submodule.iSup_induction' with
      | mem a u hu =>
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [deg_zero, Submodule.mem_bot] at hu
          simp [hu]
        induction hv using Submodule.iSup_induction' with
        | mem b v hv =>
          induction hv using Submodule.iSup_induction' with
          | mem hb v hv =>
            exact Submodule.mem_iSup_of_mem (a + b)
              (Submodule.mem_iSup_of_mem (by omega) (lie_mem hu hv))
          | zero => simp
          | add p q _ _ hp hq => rw [lie_add]; exact add_mem hp hq
        | zero => simp
        | add p q _ _ hp hq => rw [lie_add]; exact add_mem hp hq
      | zero => simp
      | add p q _ _ hp hq => rw [add_lie]; exact add_mem hp hq
    exact key u (by rw [iSup_deg]; trivial) v hv

section

variable {L : Type*} [LieRing L] [LieAlgebra K L] (π : F K d →ₗ⁅K⁆ L)

/-- The image of an element of degree `n` lies in `C^n`. -/
lemma map_mem_lcs {n : ℕ} {u : F K d} (hu : u ∈ deg K d n) :
    π u ∈ lowerCentralSeries K L L (n - 1) := by
  have key : ∀ l : List (Fin d), l ≠ [] →
      π (word l) ∈ lowerCentralSeries K L L (l.length - 1) := by
    refine pos_induction (P := fun n u => π u ∈ lowerCentralSeries K L L (n - 1))
      (fun i => by simp) ?_
    intro i n u hn _ ih
    rw [LieHom.map_lie, show n + 1 - 1 = (n - 1) + 1 by omega, lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih
  refine deg_induction (P := fun u => π u ∈ lowerCentralSeries K L L (n - 1)) (fun l hl => ?_)
    (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a ha => by rw [map_smul]; exact (lowerCentralSeries K L L (n - 1)).toSubmodule.smul_mem c ha) hu
  rcases eq_or_ne l [] with rfl | h
  · simp [wrd]
  · exact hl ▸ key l h

/-- The components of degrees `1, …, j` in `L/C^{j+1}`. -/
def gmap (j : ℕ) : ((i : Finset.Icc 1 j) → deg K d i) →ₗ[K]
    L ⧸ (lowerCentralSeries K L L j).toSubmodule :=
  ∑ i : Finset.Icc 1 j, (lowerCentralSeries K L L j).toSubmodule.mkQ ∘ₗ π.toLinearMap ∘ₗ
    (deg K d i).subtype ∘ₗ LinearMap.proj i

lemma gmap_apply (j : ℕ) (f : (i : Finset.Icc 1 j) → deg K d i) :
    gmap π j f = ∑ i, (lowerCentralSeries K L L j).toSubmodule.mkQ (π (f i)) := by
  simp [gmap]

lemma gmap_single (j n : ℕ) (hn : n ∈ Finset.Icc 1 j) (u : deg K d n) :
    gmap π j (Pi.single (M := fun i : Finset.Icc 1 j => deg K d i) ⟨n, hn⟩ u) =
      (lowerCentralSeries K L L j).toSubmodule.mkQ (π u) := by
  rw [gmap_apply, Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp
  · simp

/-- The degrees `1, …, j` span `L/C^{j+1}`. -/
lemma gmap_surjective (hπ : Function.Surjective π) (j : ℕ) :
    Function.Surjective (gmap π j) := by
  set C := (lowerCentralSeries K L L j).toSubmodule with hC
  have : (⨆ n, deg K d n) ≤ (LinearMap.range (gmap π j)).comap (C.mkQ ∘ₗ π.toLinearMap) := by
    refine iSup_le fun n u hu => ?_
    rw [Submodule.mem_comap]
    by_cases hn : n ∈ Finset.Icc 1 j
    · exact ⟨_, gmap_single π j n hn ⟨u, hu⟩⟩
    · rw [Finset.mem_Icc] at hn
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [deg_zero, Submodule.mem_bot] at hu
        simp [hu]
      · have : (C.mkQ ∘ₗ π.toLinearMap) u = 0 :=
          (Submodule.Quotient.mk_eq_zero C).2
            (antitone_lowerCentralSeries K L L (by omega) (map_mem_lcs π hu))
        rw [this]; exact zero_mem _
  intro y
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective C y
  obtain ⟨u, rfl⟩ := hπ z
  rw [iSup_deg] at this
  exact this Submodule.mem_top

end

/-- `dim L/C^{j+1} ≤ w_1 + ⋯ + w_j` for `L` generated by `d` elements. -/
theorem finrank_quotient_lcs_le {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (π : F K d →ₗ⁅K⁆ L) (hπ : Function.Surjective π) (j : ℕ) :
    finrank K (L ⧸ (lowerCentralSeries K L L j).toSubmodule) ≤
      ∑ i ∈ Finset.Icc 1 j, finrank K (deg K d i) := by
  have := LinearMap.finrank_le_finrank_of_surjective (gmap_surjective π hπ j)
  rwa [finrank_pi_fintype, Finset.sum_coe_sort (Finset.Icc 1 j)
    fun i => finrank K (deg K d i)] at this

/-- **(a)** The bound, for every quadratic Lie algebra with `d` generators and `C^{2m} = 0`. -/
theorem bound {m : ℕ} {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {B : L →ₗ[K] L →ₗ[K] K} (hB : IsQuadratic B) (π : F K d →ₗ⁅K⁆ L)
    (hπ : Function.Surjective π) (hm : 1 ≤ m) (h : lowerCentralSeries K L L (2 * m - 1) = ⊥) :
    finrank K L ≤ ∑ i ∈ Finset.Icc 1 (m - 1), finrank K (deg K d i) +
      ∑ i ∈ Finset.Icc 1 m, finrank K (deg K d i) :=
  (finrank_le_quotients hB m hm h).trans
    (Nat.add_le_add (finrank_quotient_lcs_le π hπ _) (finrank_quotient_lcs_le π hπ _))

end MaximalQuadratic

end
