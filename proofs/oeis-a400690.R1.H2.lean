import OMAReductions.R_oeis_a400690_R1

-- Credit: @manolosake
theorem OMA.solution : OMA.R_oeis_a400690_R1.H2 := by
  intro m r hr hlarge hp
  have table : ∀ a : Fin 210,
      ((3 ≤ a.val ∧ a.val ≤ 10) ∨ (200 ≤ a.val ∧ a.val ≤ 207)) →
        ∃ d : Fin 8, 2 ≤ d.val ∧ d.val ∣ 210 ∧ d.val ∣ a.val := by decide +kernel
  obtain ⟨d, hd, h210, hres⟩ := table ⟨r, by omega⟩ hr
  have hdiv : d.val ∣ 210 * m + r := dvd_add (dvd_mul_of_dvd_left h210 m) hres
  have hlt := d.isLt
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
