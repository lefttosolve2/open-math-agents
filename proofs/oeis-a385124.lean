import OMAStatements.S_oeis_a385124
import Mathlib

namespace OMA.A385124Proof

open OMA.S_oeis_a385124

/-- The seven constant terms. -/
def cc : Fin 7 → ℕ := ![1, 11, 13, 17, 19, 23, 29]

lemma cc_not_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ 210) (i : Fin 7) : ¬ p ∣ cc i := by
  have hp2 := hp.two_le
  have hle : p ≤ 210 := Nat.le_of_dvd (by norm_num) h
  intro hc
  have hci : cc i = 1 ∨ (cc i).Prime ∧ 7 < cc i := by
    fin_cases i <;> norm_num [cc]
  rcases hci with h1 | ⟨h1, h2⟩
  · rw [h1] at hc; exact hp.not_dvd_one hc
  · rcases (Nat.prime_dvd_prime_iff_eq hp h1).mp hc with rfl
    have : cc i ∣ 2 * 3 * 5 * 7 := by simpa using h
    rcases (Nat.Prime.dvd_mul h1).mp this with h3 | h3
    · rcases (Nat.Prime.dvd_mul h1).mp h3 with h4 | h4
      · rcases (Nat.Prime.dvd_mul h1).mp h4 with h5 | h5
        · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
        · exact absurd (Nat.le_of_dvd (by norm_num) h5) (by omega)
      · exact absurd (Nat.le_of_dvd (by norm_num) h4) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)

lemma one_bad {p c s u : ℕ} (hp : p.Prime) (hp210 : ¬ p ∣ 210) (hs : p ∣ c + 210 * s)
    (hu : p ∣ c + 210 * u) (hsu : s < u) (hup : u - s < p) : False := by
  obtain ⟨w, rfl⟩ : ∃ w, u = s + w := ⟨u - s, by omega⟩
  have e : c + 210 * (s + w) = (c + 210 * s) + 210 * w := by ring
  rw [e] at hu
  have h1 : p ∣ 210 * w := (Nat.dvd_add_right hs).mp hu
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact hp210 h
  · have : p ≤ w := Nat.le_of_dvd (by omega) h
    omega

lemma admissible (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ i : Fin 7, ¬ p ∣ cc i + 210 * n := by
  by_cases h : p ∣ 210
  · refine ⟨0, fun i hi => cc_not_dvd hp h i (by simpa using hi)⟩
  · have hp11 : 11 ≤ p := by
      have hp2 := hp.two_le
      by_contra hlt
      interval_cases p <;> revert h hp <;> decide
    by_contra H
    push Not at H
    choose f hf using fun n : Fin 8 => H n
    have hinj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hy := hf y
        rw [← hxy] at hy
        exact one_bad hp h (hf x) hy hlt (by omega)
      · have hx := hf x
        rw [hxy] at hx
        exact one_bad hp h (hf y) hx hlt (by omega)
    have := Fintype.card_le_of_injective f hinj
    simp at this

lemma np {x d : ℕ} (h : d ∣ x) (h1 : 1 < d) (h2 : d < x) : ¬ x.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd d h with h | h <;> omega

lemma count_seven (m : ℕ) (hm : 1 ≤ m) (hpr : ∀ i : Fin 7, (cc i + 210 * m).Prime) :
    ((Finset.Ioo (30 * (7 * m)) (30 * (7 * m) + 30)).filter Nat.Prime).card = 7 := by
  have e : Finset.Ioo (30 * (7 * m)) (30 * (7 * m) + 30) =
      (Finset.Ioo 0 30).map (addLeftEmbedding (210 * m)) := by
    rw [Finset.map_add_left_Ioo]; congr 1 <;> ring
  rw [e, Finset.filter_map, Finset.card_map]
  have h0 := hpr 0; have h1 := hpr 1; have h2 := hpr 2; have h3 := hpr 3
  have h4 := hpr 4; have h5 := hpr 5; have h6 := hpr 6
  simp only [cc, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3 h4 h5 h6
  have hS : (Finset.Ioo 0 30).filter (Nat.Prime ∘ addLeftEmbedding (210 * m)) =
      ({1, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioo, Function.comp, addLeftEmbedding_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj0, hj30⟩, hp⟩
      interval_cases j <;> first
        | exact absurd hp (np (d := 2) (by omega) (by norm_num) (by omega))
        | exact absurd hp (np (d := 3) (by omega) (by norm_num) (by omega))
        | exact absurd hp (np (d := 5) (by omega) (by norm_num) (by omega))
        | exact absurd hp (np (d := 7) (by omega) (by norm_num) (by omega))
        | simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, ?_⟩ <;>
        (rw [add_comm]; assumption)
  rw [hS]; rfl

theorem main_proof : DicksonConjecture → A385124.Infinite := by
  intro hD
  have hM := hD 7 cc (fun _ => 210) (fun _ => by norm_num) admissible
  have hinj : Set.InjOn (fun m : ℕ => 7 * m) {n : ℕ | ∀ i, (cc i + (fun _ => 210) i * n).Prime} := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  refine Set.Infinite.mono ?_ (hM.image hinj)
  rintro k ⟨m, hm, rfl⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have := hm 0
    simp [cc, show m = 0 by omega] at this
    exact Nat.not_prime_one this
  exact count_seven m hm1 hm

end OMA.A385124Proof

open OMA.A385124Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a385124.main := main_proof
