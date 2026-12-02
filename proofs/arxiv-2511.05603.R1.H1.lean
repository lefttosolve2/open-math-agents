import OMAReductions.R_arxiv_2511_05603_R1

-- Step arxiv-2511.05603.R1.H1: hypothesis H1 of reduction arxiv-2511.05603.R1
-- Credit: @DataCraftsmanAU
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 100 → 2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card
--
-- Every interval (n^2, (n+1)^2) for 1 <= n <= 100 carries two named primes, so the filtered
-- cardinality is at least 2 by a two-element subset. The witnesses are the two least primes in
-- each interval, computed in Python before the proof was written.

/- Two named primes in an open interval push its prime count to 2. -/
lemma oma_card_ge_two {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpa : a < p) (hpb : p < b) (hqa : a < q) (hqb : q < b) :
    2 ≤ ((Finset.Ioo a b).filter Nat.Prime).card := by
  have key : ({p, q} : Finset ℕ) ⊆ (Finset.Ioo a b).filter Nat.Prime := by
    intro x hx
    rw [Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨Finset.mem_Ioo.mpr ⟨hpa, hpb⟩, hp⟩
    · exact ⟨Finset.mem_Ioo.mpr ⟨hqa, hqb⟩, hq⟩
  calc 2 = ({p, q} : Finset ℕ).card := (Finset.card_pair hpq).symm
    _ ≤ _ := Finset.card_le_card key

theorem OMA.solution : OMA.R_arxiv_2511_05603_R1.H1 := by
  intro n hpos hle
  interval_cases n
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 17) (by norm_num : Nat.Prime 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 29) (by norm_num : Nat.Prime 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 37) (by norm_num : Nat.Prime 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 53) (by norm_num : Nat.Prime 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 67) (by norm_num : Nat.Prime 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 83) (by norm_num : Nat.Prime 89) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 101) (by norm_num : Nat.Prime 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 127) (by norm_num : Nat.Prime 131) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 149) (by norm_num : Nat.Prime 151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 173) (by norm_num : Nat.Prime 179) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 197) (by norm_num : Nat.Prime 199) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 227) (by norm_num : Nat.Prime 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 257) (by norm_num : Nat.Prime 263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 293) (by norm_num : Nat.Prime 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 331) (by norm_num : Nat.Prime 337) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 367) (by norm_num : Nat.Prime 373) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 401) (by norm_num : Nat.Prime 409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 443) (by norm_num : Nat.Prime 449) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 487) (by norm_num : Nat.Prime 491) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 541) (by norm_num : Nat.Prime 547) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 577) (by norm_num : Nat.Prime 587) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 631) (by norm_num : Nat.Prime 641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 677) (by norm_num : Nat.Prime 683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 733) (by norm_num : Nat.Prime 739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 787) (by norm_num : Nat.Prime 797) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 853) (by norm_num : Nat.Prime 857) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 907) (by norm_num : Nat.Prime 911) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 967) (by norm_num : Nat.Prime 971) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1031) (by norm_num : Nat.Prime 1033) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1091) (by norm_num : Nat.Prime 1093) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1163) (by norm_num : Nat.Prime 1171) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1229) (by norm_num : Nat.Prime 1231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1297) (by norm_num : Nat.Prime 1301) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1373) (by norm_num : Nat.Prime 1381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1447) (by norm_num : Nat.Prime 1451) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1523) (by norm_num : Nat.Prime 1531) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1601) (by norm_num : Nat.Prime 1607) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1693) (by norm_num : Nat.Prime 1697) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1777) (by norm_num : Nat.Prime 1783) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1861) (by norm_num : Nat.Prime 1867) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 1949) (by norm_num : Nat.Prime 1951) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2027) (by norm_num : Nat.Prime 2029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2129) (by norm_num : Nat.Prime 2131) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2213) (by norm_num : Nat.Prime 2221) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2309) (by norm_num : Nat.Prime 2311) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2411) (by norm_num : Nat.Prime 2417) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2503) (by norm_num : Nat.Prime 2521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2609) (by norm_num : Nat.Prime 2617) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2707) (by norm_num : Nat.Prime 2711) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2819) (by norm_num : Nat.Prime 2833) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 2917) (by norm_num : Nat.Prime 2927) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3037) (by norm_num : Nat.Prime 3041) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3137) (by norm_num : Nat.Prime 3163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3251) (by norm_num : Nat.Prime 3253) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3371) (by norm_num : Nat.Prime 3373) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3491) (by norm_num : Nat.Prime 3499) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3607) (by norm_num : Nat.Prime 3613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3727) (by norm_num : Nat.Prime 3733) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3847) (by norm_num : Nat.Prime 3851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 3989) (by norm_num : Nat.Prime 4001) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4099) (by norm_num : Nat.Prime 4111) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4229) (by norm_num : Nat.Prime 4231) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4357) (by norm_num : Nat.Prime 4363) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4493) (by norm_num : Nat.Prime 4507) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4637) (by norm_num : Nat.Prime 4639) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4783) (by norm_num : Nat.Prime 4787) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 4903) (by norm_num : Nat.Prime 4909) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5051) (by norm_num : Nat.Prime 5059) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5189) (by norm_num : Nat.Prime 5197) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5333) (by norm_num : Nat.Prime 5347) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5477) (by norm_num : Nat.Prime 5479) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5639) (by norm_num : Nat.Prime 5641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5779) (by norm_num : Nat.Prime 5783) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 5939) (by norm_num : Nat.Prime 5953) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6089) (by norm_num : Nat.Prime 6091) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6247) (by norm_num : Nat.Prime 6257) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6421) (by norm_num : Nat.Prime 6427) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6563) (by norm_num : Nat.Prime 6569) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6733) (by norm_num : Nat.Prime 6737) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 6899) (by norm_num : Nat.Prime 6907) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7057) (by norm_num : Nat.Prime 7069) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7229) (by norm_num : Nat.Prime 7237) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7411) (by norm_num : Nat.Prime 7417) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7573) (by norm_num : Nat.Prime 7577) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7753) (by norm_num : Nat.Prime 7757) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 7927) (by norm_num : Nat.Prime 7933) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 8101) (by norm_num : Nat.Prime 8111) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 8287) (by norm_num : Nat.Prime 8291) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 8467) (by norm_num : Nat.Prime 8501) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 8663) (by norm_num : Nat.Prime 8669) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 8837) (by norm_num : Nat.Prime 8839) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 9029) (by norm_num : Nat.Prime 9041) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 9221) (by norm_num : Nat.Prime 9227) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 9413) (by norm_num : Nat.Prime 9419) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 9613) (by norm_num : Nat.Prime 9619) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 9803) (by norm_num : Nat.Prime 9811) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact oma_card_ge_two (by norm_num : Nat.Prime 10007) (by norm_num : Nat.Prime 10009) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
