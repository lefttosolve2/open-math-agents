import OMAReductions.R_oeis_a352259_R1_H2_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_oeis_a352259_R1_H2_R1.H1 := by
  intro n hslices
  rcases hslices with ⟨w, a, b, hw, hform⟩
  rcases hform with hsq | h27 | h25 | h32
  · by_cases hba : b ≤ a
    · refine ⟨w, a - b, b, 2, hw, ?_⟩
      rw [hsq]
      have hxy : a - b + b = a := by omega
      have hcalc : w + (a - b)^2 + 2*b^2 + 3*2^2 + (a - b)*b*2 =
          w + 12 + (a - b + b)^2 + b^2 := by ring
      rw [hcalc, hxy]
    · refine ⟨w, b - a, a, 2, hw, ?_⟩
      rw [hsq]
      have hxy : b - a + a = b := by omega
      have hcalc : w + (b - a)^2 + 2*a^2 + 3*2^2 + (b - a)*a*2 =
          w + 12 + a^2 + (b - a + a)^2 := by ring
      rw [hcalc, hxy]
  · rcases h27 with ⟨ha_le, hb_le, hn⟩
    refine ⟨w, 2*a - b, b - a, 3, hw, ?_⟩
    rw [hn]
    have hxy : 2*a - b + (b - a) = a := by omega
    have hxy2 : 2*a - b + 2*(b - a) = b := by omega
    have hcalc : w + (2*a - b)^2 + 2*(b - a)^2 + 3*3^2 + (2*a - b)*(b - a)*3 =
        w + 27 + (2*a - b + (b - a)) * (2*a - b + 2*(b - a)) := by ring
    rw [hcalc, hxy, hxy2]
  · rcases h25 with ⟨h2a, hb3a, hn⟩
    refine ⟨w, 5, 3*a - b, b - 2*a, hw, ?_⟩
    rw [hn]
    have hyz : 3*a - b + (b - 2*a) = a := by omega
    have hyz2 : 2*(3*a - b) + 3*(b - 2*a) = b := by omega
    have hcalc : w + 5^2 + 2*(3*a - b)^2 + 3*(b - 2*a)^2 + 5*(3*a - b)*(b - 2*a) =
        w + 25 + (3*a - b + (b - 2*a)) * (2*(3*a - b) + 3*(b - 2*a)) := by ring
    rw [hcalc, hyz, hyz2]
  · rcases h32 with ⟨ha_le, hb3a, hpar, hn⟩
    let z := (b - a) / 2
    let x := a - z
    refine ⟨w, x, 4, z, hw, ?_⟩
    rw [hn]
    have hxz : x + z = a := by omega
    have hxz2 : x + 3*z = b := by omega
    have hcalc : w + x^2 + 2*4^2 + 3*z^2 + x*4*z =
        w + 32 + (x + z) * (x + 3*z) := by ring
    rw [hcalc, hxz, hxz2]
