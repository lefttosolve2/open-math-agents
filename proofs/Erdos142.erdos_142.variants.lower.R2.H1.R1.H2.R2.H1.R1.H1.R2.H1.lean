import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2

/-! Random coloring and alteration for sparse families of three-term progressions. -/

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
  (monochrom_family rounds bridge)

-- The mean monochromatic count and the greedy remainder cover are from @Mapika's #41693.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H1 := by
  classical
  intro S k hk budget
  let P := (S.powersetCard 3).filter (fun e => ∃ a d : ℕ, 0 < d ∧ e = {a, a+d, a+2*d})
  let v (e : Finset ℕ) : Finset ↥S := S.attach.filter (fun x => x.val ∈ e)
  have edge {e : Finset ℕ} (he : e ∈ P) : e ⊆ S ∧ e.card = 3 :=
    mem_powersetCard.mp (mem_filter.mp he).1
  have size (e : Finset ℕ) (he : e ∈ P) : (v e).card = 3 := by
    have h : S.filter (· ∈ e) = e := by
      ext x
      exact mem_filter.trans ⟨And.right, fun hx => ⟨(edge he).1 hx, hx⟩⟩
    change (S.attach.filter (fun x => x.val ∈ e)).card = 3
    have hmap := congrArg Finset.card (Finset.filter_attach (· ∈ e) S)
    exact hmap.trans (by simp only [card_map, card_attach, h, (edge he).2])
  obtain ⟨c, M, hM, count⟩ := monochrom_family P v size k hk
  let d (x : ℕ) : Fin k := if h : x ∈ S then c ⟨x,h⟩ else ⟨0,hk⟩
  let pick (e : Finset ℕ) := if h : e.Nonempty then e.min' h else 0
  let D := M.image pick
  have chosen {e : Finset ℕ} (he : e ∈ M) : pick e ∈ e := by
    have hn := card_pos.mp (show 0 < e.card by rw [(edge ((hM e).mp he).1).2]; decide)
    simpa [pick, hn] using min'_mem e hn
  have subD : D ⊆ S := by
    rintro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (edge ((hM e).mp he).1).1 (chosen he)
  have hD : 2 * D.card ≤ k * (k+1) := by
    apply Nat.le_of_mul_le_mul_left (c := k^2) _ (by positivity)
    calc
      _ = 2 * (k^2 * D.card) := by ring
      _ ≤ 2 * P.card := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
        (card_image_le (s := M) (f := pick))).trans count)
      _ ≤ k^3 * (k+1) := budget
      _ = _ := by ring
  obtain ⟨A, coversD, freeD⟩ := rounds k D hD
  let B (i : Fin k) := (S \ D).filter (fun x => d x = i)
  have hB (i : Fin k) : B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    refine ⟨fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1, bridge _ ?_⟩
    intro a t ht ha hb hh
    let e : Finset ℕ := {a, a+t, a+2*t}
    have he : e ⊆ B i := by
      intro x hx
      simp only [e, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsub : e ⊆ S := fun x hx => (mem_sdiff.mp (mem_filter.mp (he hx)).1).1
    have hcard : e.card = 3 :=
      card_eq_three.mpr ⟨a, a+t, a+2*t, by omega, by omega, by omega, rfl⟩
    have hm : e ∈ M := (hM e).mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,
      a,t,ht,rfl⟩, i, fun x hx => by
        have hx' := (mem_filter.mp hx).2
        simpa [d, hsub hx'] using (mem_filter.mp (he hx')).2⟩
    exact (mem_sdiff.mp (mem_filter.mp (he (chosen hm))).1).2 (mem_image_of_mem _ hm)
  refine ⟨Fin.append B A, ?_, ?_⟩
  · intro x hx
    by_cases hd : x ∈ D
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (coversD hd)
      exact mem_biUnion.mpr ⟨Fin.natAdd k i, mem_univ _, by simpa only [Fin.append_right] using hi⟩
    · exact mem_biUnion.mpr ⟨Fin.castAdd k (d x), mem_univ _, by
        simpa [B] using mem_sdiff.mpr ⟨hx, hd⟩⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hB j
    · simpa only [Fin.append_right] using And.intro ((freeD j).1.trans subD) (bridge _ (freeD j).2)
