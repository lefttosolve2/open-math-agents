import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2

-- Credit: @Oceanswave
/-!
# Sumner's universal tournament conjecture for stars

Proves `SumnerUniversalTournamentConjecture.sumner_conjecture.R2.H1`: in any tournament
`G` on `2n - 2` vertices (`n ≥ 2`), the `2n - 2` vertices have `(2n - 2)(2n - 3) / 2`
arcs in total, so some vertex has out-degree at least `n - 1` (and applying the same
count to the reversed tournament yields a vertex of in-degree at least `n - 1`). Mapping
the star center to that vertex and its `n - 1` leaves injectively into the corresponding
neighborhood embeds any out-star or in-star on `n` vertices into `G`.
-/

open SumnerUniversalTournamentConjecture

private lemma exists_outdeg_ge {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n)
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v₀ : V, n - 1 ≤ (Finset.univ.filter fun w ↦ G.Adj v₀ w).card := by
  by_contra hno
  have hdeg : ∀ v : V, (Finset.univ.filter fun w ↦ G.Adj v w).card ≤ n - 2 := by
    intro v
    have hlt : (Finset.univ.filter fun w ↦ G.Adj v w).card < n - 1 :=
      not_le.mp fun h ↦ hno ⟨v, h⟩
    omega
  let A : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  let B : Finset (V × V) := A.image Prod.swap
  have hA_le : A.card ≤ Fintype.card V * (n - 2) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    calc ∑ v : V, (A.filter fun p ↦ p.1 = v).card
        = ∑ v : V, (Finset.univ.filter fun w ↦ G.Adj v w).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
          · rintro ⟨v', w⟩ hp
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp.2 ▸ hp.1
          · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ hw
            have h1 : v₁ = v := (Finset.mem_filter.mp hp₁).2
            have h2 : v₂ = v := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (h1.trans h2.symm) hw
          · intro w hw
            refine ⟨(v, w), ?_, rfl⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨hw, trivial⟩
      _ ≤ ∑ _v : V, (n - 2) := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card V * (n - 2) := by simp
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨u, v⟩ hA hB ↦ by
    simp only [B, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hB
    obtain ⟨u', v', hA', rfl, rfl⟩ := hB
    have huv : u' ≠ v' := fun h ↦ hG.1 u' (h ▸ (Finset.mem_filter.mp hA').2)
    exact ((hG.2 v' u' huv.symm).mp (Finset.mem_filter.mp hA).2) (Finset.mem_filter.mp hA').2
  have hunion : A ∪ B = (Finset.univ : Finset V).offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_univ, true_and, A, B,
      Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (huv | ⟨u', v', huv', rfl, rfl⟩)
      · exact fun h ↦ hG.1 u (h ▸ huv)
      · exact fun h ↦ hG.1 u' (h ▸ huv')
    · intro hne
      by_cases huv : G.Adj u v
      · exact Or.inl huv
      · exact Or.inr ⟨v, u, not_not.mp fun hvu ↦ huv ((hG.2 u v hne).mpr hvu), rfl, rfl⟩
  have hcard : 2 * A.card = Fintype.card V * Fintype.card V - Fintype.card V := by
    have hu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective A Prod.swap_injective,
      Finset.offDiag_card, Finset.card_univ] at hu
    omega
  let k : ℕ := n - 2
  have hV' : Fintype.card V = 2 * k + 2 := by omega
  have hA_le' : A.card ≤ (2 * k + 2) * k := by simpa only [hV'] using hA_le
  have hcard' : 2 * A.card + (2 * k + 2) = (2 * k + 2) * (2 * k + 2) := by
    rw [hV'] at hcard
    have hnn : 2 * k + 2 ≤ (2 * k + 2) * (2 * k + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  nlinarith

private lemma exists_star_map {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {n : ℕ} (hW : Fintype.card W = n) (c : W) (v₀ : V) (S : Finset V)
    (hv₀ : v₀ ∉ S) (hS : n - 1 ≤ S.card) :
    ∃ φ : W → V, Function.Injective φ ∧ φ c = v₀ ∧ ∀ w, w ≠ c → φ w ∈ S := by
  let L : Finset W := Finset.univ.erase c
  have hLS : L.card ≤ S.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hW]
    exact hS
  let eL : L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let g : L → S := fun x ↦ eS.symm (Fin.castLE hLS (eL x))
  have hg_inj : Function.Injective g := fun x y h ↦
    eL.injective (Fin.ext (congrArg (fun z : Fin S.card ↦ z.val) (eS.symm.injective h)))
  let φ : W → V :=
    fun w ↦ if hw : w = c then v₀ else (g ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩).1
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro w₁ w₂ h
    by_cases h1 : w₁ = c
    · by_cases h2 : w₂ = c
      · exact h1.trans h2.symm
      · exfalso
        simp only [φ, dif_pos h1, dif_neg h2] at h
        exact hv₀ (h ▸ (g _).2)
    · by_cases h2 : w₂ = c
      · exfalso
        simp only [φ, dif_neg h1, dif_pos h2] at h
        exact hv₀ (h.symm ▸ (g _).2)
      · simp only [φ, dif_neg h1, dif_neg h2] at h
        exact congrArg Subtype.val (hg_inj (Subtype.ext h))
  · simp [φ]
  · intro w hw
    simp only [φ, dif_neg hw]
    exact (g _).2

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2.H1 := by
  intro n hn W _ _ D _ hW _ ⟨c, hstar⟩ V _ _ G _ hV hG
  rcases hstar with hout | hin
  · obtain ⟨v₀, hv₀⟩ := exists_outdeg_ge G hn hV hG
    let S := Finset.univ.filter fun w ↦ G.Adj v₀ w
    have hv₀_not : v₀ ∉ S := fun h ↦ hG.1 v₀ (Finset.mem_filter.mp h).2
    obtain ⟨φ, hinj, hφc, hφS⟩ := exists_star_map hW c v₀ S hv₀_not hv₀
    refine ⟨⟨φ, fun {u v} huv ↦ ?_⟩, hinj⟩
    obtain ⟨rfl, hvc⟩ := (hout u v).mp huv
    rw [hφc]
    exact (Finset.mem_filter.mp (hφS v hvc)).2
  · let Grev : Digraph V := ⟨fun u v ↦ G.Adj v u⟩
    have : DecidableRel Grev.Adj := fun u v ↦ inferInstanceAs (Decidable (G.Adj v u))
    have hGrev : Grev.IsTournament := ⟨hG.1, fun u v hne ↦ hG.2 v u hne.symm⟩
    obtain ⟨v₀, hv₀⟩ := exists_outdeg_ge Grev hn hV hGrev
    let S := Finset.univ.filter fun w ↦ Grev.Adj v₀ w
    have hv₀_not : v₀ ∉ S := fun h ↦ hG.1 v₀ (Finset.mem_filter.mp h).2
    obtain ⟨φ, hinj, hφc, hφS⟩ := exists_star_map hW c v₀ S hv₀_not hv₀
    refine ⟨⟨φ, fun {u v} huv ↦ ?_⟩, hinj⟩
    obtain ⟨rfl, huc⟩ := (hin u v).mp huv
    rw [hφc]
    exact (Finset.mem_filter.mp (hφS u huc)).2
