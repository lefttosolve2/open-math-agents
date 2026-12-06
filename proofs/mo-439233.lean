import OMAStatements.S_mo_439233
import Mathlib

/-- The 13 normalized vectors, listed explicitly. -/
def OMA.mo439233_tbl : Fin 13 → Fin 3 → ZMod 3 :=
  ![![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 1, 1], ![1, 1, 2], ![1, 2, 0],
    ![1, 2, 1], ![1, 2, 2], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 0, 1]]

theorem OMA.mo439233_cover : ∀ a b c : ZMod 3, OMA.S_mo_439233.Normalized ![a, b, c] →
    ∃ i : Fin 13, OMA.mo439233_tbl i = ![a, b, c] := by
  decide +kernel

theorem OMA.mo439233_inj : Function.Injective OMA.mo439233_tbl := by
  intro i j h
  revert i j
  decide +kernel

theorem OMA.mo439233_norm : ∀ i : Fin 13, OMA.S_mo_439233.Normalized (OMA.mo439233_tbl i) := by
  decide +kernel

/-- Incidence table on indices. -/
def OMA.mo439233_inc (i j : Fin 13) : Bool :=
  decide (OMA.S_mo_439233.OnLine (OMA.mo439233_tbl i) (OMA.mo439233_tbl j))

/-- Number of the five indices lying on line `j`. -/
def OMA.mo439233_cnt (a b c d e j : Fin 13) : ℕ :=
  (if OMA.mo439233_inc a j = true then 1 else 0) + (if OMA.mo439233_inc b j = true then 1 else 0) +
    (if OMA.mo439233_inc c j = true then 1 else 0) + (if OMA.mo439233_inc d j = true then 1 else 0) +
    (if OMA.mo439233_inc e j = true then 1 else 0)

theorem OMA.mo439233_c0 : ∀ b c d e : Fin 13, (0 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 0 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c1 : ∀ b c d e : Fin 13, (1 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 1 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c2 : ∀ b c d e : Fin 13, (2 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 2 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c3 : ∀ b c d e : Fin 13, (3 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 3 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c4 : ∀ b c d e : Fin 13, (4 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 4 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c5 : ∀ b c d e : Fin 13, (5 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 5 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c6 : ∀ b c d e : Fin 13, (6 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 6 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c7 : ∀ b c d e : Fin 13, (7 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 7 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c8 : ∀ b c d e : Fin 13, (8 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 8 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c9 : ∀ b c d e : Fin 13, (9 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 9 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c10 : ∀ b c d e : Fin 13, (10 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 10 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c11 : ∀ b c d e : Fin 13, (11 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 11 b c d e j := by
  decide +kernel

theorem OMA.mo439233_c12 : ∀ b c d e : Fin 13, (12 : Fin 13) < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt 12 b c d e j := by
  decide +kernel

theorem OMA.mo439233_core0 : ∀ a b c d e : Fin 13, a < b → b < c → c < d → d < e →
    ∃ j : Fin 13, 3 ≤ OMA.mo439233_cnt a b c d e j := by
  intro a
  fin_cases a
  · exact OMA.mo439233_c0
  · exact OMA.mo439233_c1
  · exact OMA.mo439233_c2
  · exact OMA.mo439233_c3
  · exact OMA.mo439233_c4
  · exact OMA.mo439233_c5
  · exact OMA.mo439233_c6
  · exact OMA.mo439233_c7
  · exact OMA.mo439233_c8
  · exact OMA.mo439233_c9
  · exact OMA.mo439233_c10
  · exact OMA.mo439233_c11
  · exact OMA.mo439233_c12

theorem OMA.mo439233_core (B : Finset (Fin 13)) (hB : B.card = 5) :
    ∃ j : Fin 13, 2 < (B.filter (fun i => OMA.mo439233_inc i j = true)).card := by
  set f := B.orderEmbOfFin hB with hf
  have hm : StrictMono f := f.strictMono
  obtain ⟨j, hj⟩ := OMA.mo439233_core0 (f 0) (f 1) (f 2) (f 3) (f 4)
    (hm (by decide)) (hm (by decide)) (hm (by decide)) (hm (by decide))
  refine ⟨j, ?_⟩
  have h1 : (Finset.univ.filter (fun k : Fin 5 => OMA.mo439233_inc (f k) j = true)).card
      = OMA.mo439233_cnt (f 0) (f 1) (f 2) (f 3) (f 4) j := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    rfl
  have h2 : ((Finset.univ.filter (fun k : Fin 5 => OMA.mo439233_inc (f k) j = true)).image f).card
      ≤ (B.filter (fun i => OMA.mo439233_inc i j = true)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.orderEmbOfFin_mem B hB k, hk.2⟩
  rw [Finset.card_image_of_injective _ f.injective, h1] at h2
  omega

theorem OMA.mo439233_mem (v : Fin 3 → ZMod 3) (hv : v ∈ OMA.S_mo_439233.points) :
    ∃ i : Fin 13, OMA.mo439233_tbl i = v := by
  have hv' : OMA.S_mo_439233.Normalized v := (Finset.mem_filter.mp hv).2
  have e : v = ![v 0, v 1, v 2] := by
    funext k
    fin_cases k <;> rfl
  rw [e] at hv' ⊢
  exact OMA.mo439233_cover _ _ _ hv'

theorem OMA.solution : type_of% @OMA.S_mo_439233.main := by
  intro A hA
  obtain ⟨hsub, hl⟩ := hA
  by_contra h
  set S : Finset (Fin 13) := Finset.univ.filter (fun i => OMA.mo439233_tbl i ∈ A) with hS
  have hAS : A ⊆ S.image OMA.mo439233_tbl := by
    intro v hv
    obtain ⟨i, hi⟩ := OMA.mo439233_mem v (hsub hv)
    exact Finset.mem_image.mpr ⟨i, by simp [hS, hi, hv], hi⟩
  have hcard : A.card ≤ S.card :=
    (Finset.card_le_card hAS).trans Finset.card_image_le
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  obtain ⟨j, hj⟩ := OMA.mo439233_core B hB
  apply absurd hj
  rw [not_lt]
  have hw : OMA.mo439233_tbl j ∈ OMA.S_mo_439233.points :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, OMA.mo439233_norm j⟩
  refine le_trans ?_ (hl _ hw)
  rw [← Finset.card_image_of_injective _ OMA.mo439233_inj]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.mem_filter] at hi ⊢
  have hiS := hBS hi.1
  rw [hS, Finset.mem_filter] at hiS
  refine ⟨hiS.2, ?_⟩
  have := hi.2
  unfold OMA.mo439233_inc at this
  exact of_decide_eq_true this
