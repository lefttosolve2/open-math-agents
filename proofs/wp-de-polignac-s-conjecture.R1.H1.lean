import OMAReductions.R_wp_de_polignac_s_conjecture_R1
import Mathlib

/-! For `n = 2k`, the odd-witness form gives primes `p > M` with `p + 2k` prime and no prime at
the odd offsets `p + 2j`; every even `q` with `p < q` is not prime since `q > 2`. So the set of
gaps of size `n` is unbounded, hence infinite. -/

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h n hn hev
  obtain ⟨k, rfl⟩ := hev
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨p, hMp, hodd, hp, hpk, hgap⟩ := h k (by omega) (M + 1)
  refine ⟨p, ⟨hp, by rwa [show k + k = 2 * k by ring], ?_⟩, by omega⟩
  intro q hpq hqp hq
  have h2 : q % 2 = 1 := by
    by_contra hc
    have hd : 2 ∣ q := by omega
    rcases hq.eq_one_or_self_of_dvd 2 hd with h' | h'
    · omega
    · have := hp.two_le
      omega
  apply hgap ((q - p) / 2) (by omega) (by omega)
  rwa [show p + 2 * ((q - p) / 2) = q by omega]
