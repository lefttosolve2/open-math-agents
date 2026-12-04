import OMAReductions.R_oeis_a099501_R1

-- Credit: @dogaozden

open OMA.S_oeis_a099501 in
theorem OMA.R_oeis_a099501_R1.H1_holds : OMA.R_oeis_a099501_R1.H1 := by
  intro n hn
  interval_cases n
  · intro h; omega
  · intro _; exact ⟨{2}, by decide, by decide, by decide, ⟨1, by decide⟩⟩
  · intro _; exact ⟨{8}, by decide, by decide, by decide, ⟨2, by decide⟩⟩
  · intro _; exact ⟨{10, 12, 15}, by decide, by decide, by decide, ⟨30, by decide⟩⟩
  · intro _; exact ⟨{18}, by decide, by decide, by decide, ⟨3, by decide⟩⟩
  · intro _; exact ⟨{32}, by decide, by decide, by decide, ⟨4, by decide⟩⟩
  · intro _; exact ⟨{40, 45}, by decide, by decide, by decide, ⟨30, by decide⟩⟩
  · intro _; exact ⟨{50}, by decide, by decide, by decide, ⟨5, by decide⟩⟩
  · intro _; exact ⟨{72}, by decide, by decide, by decide, ⟨6, by decide⟩⟩
  · intro _; exact ⟨{98}, by decide, by decide, by decide, ⟨7, by decide⟩⟩
  · intro _; exact ⟨{104, 117}, by decide, by decide, by decide, ⟨78, by decide⟩⟩
  · intro _; exact ⟨{128}, by decide, by decide, by decide, ⟨8, by decide⟩⟩
  · intro _; exact ⟨{162}, by decide, by decide, by decide, ⟨9, by decide⟩⟩
  · intro _; exact ⟨{171, 180, 190}, by decide, by decide, by decide, ⟨1710, by decide⟩⟩
  · intro _; exact ⟨{200}, by decide, by decide, by decide, ⟨10, by decide⟩⟩
  · intro _; exact ⟨{242}, by decide, by decide, by decide, ⟨11, by decide⟩⟩
  · intro _; exact ⟨{288}, by decide, by decide, by decide, ⟨12, by decide⟩⟩
  · intro _; exact ⟨{294, 300}, by decide, by decide, by decide, ⟨210, by decide⟩⟩
  · intro _; exact ⟨{338}, by decide, by decide, by decide, ⟨13, by decide⟩⟩
  · intro _; exact ⟨{392}, by decide, by decide, by decide, ⟨14, by decide⟩⟩
  · intro _; exact ⟨{406, 420, 435}, by decide, by decide, by decide, ⟨6090, by decide⟩⟩
  · intro _; exact ⟨{450}, by decide, by decide, by decide, ⟨15, by decide⟩⟩
  · intro _; exact ⟨{512}, by decide, by decide, by decide, ⟨16, by decide⟩⟩
  · intro _; exact ⟨{539, 550}, by decide, by decide, by decide, ⟨385, by decide⟩⟩
  · intro _; exact ⟨{578}, by decide, by decide, by decide, ⟨17, by decide⟩⟩
  · intro _; exact ⟨{648}, by decide, by decide, by decide, ⟨18, by decide⟩⟩
  · intro _; exact ⟨{722}, by decide, by decide, by decide, ⟨19, by decide⟩⟩
  · intro _; exact ⟨{735, 750}, by decide, by decide, by decide, ⟨525, by decide⟩⟩
  · intro _; exact ⟨{800}, by decide, by decide, by decide, ⟨20, by decide⟩⟩
  · intro _; exact ⟨{882}, by decide, by decide, by decide, ⟨21, by decide⟩⟩
  · intro _; exact ⟨{931, 950}, by decide, by decide, by decide, ⟨665, by decide⟩⟩
