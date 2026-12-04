import OMAStatements.S_mse_3848929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3848929.main := by
  intro u v hu hv hc hlt hd
  obtain ⟨d, rfl⟩ : ∃ d, u = v + d := ⟨u - v, by omega⟩
  rw [Nat.add_sub_cancel_left] at hd ⊢
  have h2v : d ∣ 2 * v := by
    have h' : v + d + v = 2 * v + d := by ring
    rw [h'] at hd
    exact (Nat.dvd_add_left (dvd_refl d)).mp hd
  have hcd : Nat.Coprime d v := by
    have : Nat.Coprime (d + v) v := by rwa [add_comm] at hc
    exact Nat.coprime_add_self_left.mp this
  have hd2 : d ∣ 2 := hcd.dvd_of_dvd_mul_right h2v
  have := Nat.le_of_dvd (by norm_num) hd2
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  omega
