import OMAReductions.R_OeisA93818_conjecture_R1

/-!
# Proof of `OeisA93818.conjecture.R1.H1`

Exhibits explicit witnesses `n = 7, 20, 42, 77, 156` realizing `a(n) = p`
for every odd prime `p ≤ 13`, where `a(n) = gcd(num(H_n), n!)`.
-/

section

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_OeisA93818_conjecture_R1.H1 := by
  intro p hp hne2 hle13
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact absurd rfl hne2
  · exact ⟨7, by decide, by decide +kernel⟩
  · exact absurd hp (by decide)
  · exact ⟨20, by decide, by decide +kernel⟩
  · exact absurd hp (by decide)
  · exact ⟨42, by decide, by decide +kernel⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨77, by decide, by decide +kernel⟩
  · exact absurd hp (by decide)
  · exact ⟨156, by decide, by decide +kernel⟩

end
