import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H3.R2.H1 via base-p block counting.
-/

open Finset
open scoped Classical

private lemma mod_pow_div_mod {a p d r : ℕ} (hp : 0 < p) (hr : r ≤ d) :
    (a % p ^ (d + 1)) / p ^ r % p = (a / p ^ r) % p := by
  have hQ : p ^ (d + 1) = p ^ r * (p * p ^ (d - r)) := by
    calc p ^ (d + 1) = p ^ (r + (1 + (d - r))) := by congr 1; omega
      _ = p ^ r * p ^ (1 + (d - r)) := pow_add p r _
      _ = p ^ r * (p * p ^ (d - r)) := by rw [pow_add, pow_one]
  have hdiv : a = p ^ r * (p * (p ^ (d - r) * (a / p ^ (d + 1)))) + a % p ^ (d + 1) := by
    calc a = p ^ (d + 1) * (a / p ^ (d + 1)) + a % p ^ (d + 1) :=
          (Nat.div_add_mod a (p ^ (d + 1))).symm
      _ = p ^ r * (p * (p ^ (d - r) * (a / p ^ (d + 1)))) + a % p ^ (d + 1) := by
          rw [hQ]; ring
  have hpr : 0 < p ^ r := pow_pos hp r
  have hstep : a / p ^ r = p * (p ^ (d - r) * (a / p ^ (d + 1))) + (a % p ^ (d + 1)) / p ^ r := by
    conv_lhs => rw [hdiv]
    exact Nat.mul_add_div hpr _ _
  rw [hstep, Nat.mul_add_mod]

private lemma card_good_residues (p k : ℕ) (hp : 0 < p) (hk : k < p) :
    ∀ d : ℕ, ((range (p ^ (d + 1))).filter (fun x =>
      x % p ≤ k ∧ ∀ r ∈ Icc 1 d, 2 * ((x / p ^ r) % p) < p)).card ≤
      (k + 1) * ((p + 1) / 2) ^ d := by
  intro d
  induction d with
  | zero =>
    refine le_trans (card_le_card (t := range (k + 1)) ?_) (by simp)
    intro x hx
    simp only [mem_filter, mem_range, zero_add, pow_one] at hx
    rw [mem_range]
    have hmod : x % p = x := Nat.mod_eq_of_lt hx.1
    omega
  | succ d ih =>
    let Q := p ^ (d + 1)
    let Gd := (range Q).filter (fun x => x % p ≤ k ∧ ∀ r ∈ Icc 1 d, 2 * ((x / p ^ r) % p) < p)
    let Gd1 := (range (p ^ (d + 2))).filter (fun x =>
      x % p ≤ k ∧ ∀ r ∈ Icc 1 (d + 1), 2 * ((x / p ^ r) % p) < p)
    let f : ℕ → ℕ × ℕ := fun x => (x % Q, x / Q)
    have hQpos : 0 < Q := pow_pos hp (d + 1)
    have hinj : Set.InjOn f (Gd1 : Set ℕ) := by
      intro x _ y _ heq
      have h1 : x % Q = y % Q := congrArg Prod.fst heq
      have h2 : x / Q = y / Q := congrArg Prod.snd heq
      rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, h1, h2]
    have himg : Gd1.image f ⊆ Gd ×ˢ range ((p + 1) / 2) := by
      intro z hz
      rcases mem_image.mp hz with ⟨x, hx, rfl⟩
      simp only [Gd1, mem_filter, mem_range] at hx
      rcases hx with ⟨hxlt, hx0, hxd⟩
      simp only [f, Gd, mem_product, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt x hQpos, ?_, ?_⟩, ?_⟩
      · have hmod : (x % Q) % p = x % p := by
          have hdvd : p ∣ Q := dvd_pow_self p (Nat.succ_ne_zero d)
          exact Nat.mod_mod_of_dvd x hdvd
        rw [hmod]
        exact hx0
      · intro r hr
        rw [mem_Icc] at hr
        rw [mod_pow_div_mod hp hr.2]
        exact hxd r (mem_Icc.mpr ⟨hr.1, Nat.le_succ_of_le hr.2⟩)
      · have hdiv_lt : x / Q < p := by
          rw [Nat.div_lt_iff_lt_mul hQpos]
          have hQp : p * Q = p ^ (d + 2) := by dsimp only [Q]; ring
          omega
        have htop := hxd (d + 1) (mem_Icc.mpr ⟨Nat.succ_pos d, le_rfl⟩)
        have hmod : (x / Q) % p = x / Q := Nat.mod_eq_of_lt hdiv_lt
        rw [hmod] at htop
        omega
    calc Gd1.card = (Gd1.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ (Gd ×ˢ range ((p + 1) / 2)).card := card_le_card himg
      _ = Gd.card * ((p + 1) / 2) := by rw [card_product, card_range]
      _ ≤ ((k + 1) * ((p + 1) / 2) ^ d) * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) * ((p + 1) / 2) ^ (d + 1) := by rw [pow_succ]; ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 := by
  intro k M T p d hp hp2 hkp hkM hndvd hQT S
  let Q := p ^ (d + 1)
  have hp_pos : 0 < p := hp.pos
  have hQpos : 0 < Q := pow_pos hp_pos (d + 1)
  have hcop : Nat.Coprime M Q :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (d + 1)
  let B := T / Q + 1
  let G := (range Q).filter (fun x => x % p ≤ k ∧ ∀ r ∈ Icc 1 d, 2 * ((x / p ^ r) % p) < p)
  have hS_sub : S ⊆ (range B).biUnion (fun b =>
      (range Q).filter (fun u => (M * (b * Q + u + 1) - 1) % Q ∈ G) |>.image (fun u => b * Q + u)) := by
    intro t ht
    simp only [S, mem_filter, mem_range] at ht
    rcases ht with ⟨htT, ⟨i, hik, hdvd⟩, hdig⟩
    rw [mem_biUnion]
    refine ⟨t / Q, ?_, ?_⟩
    · rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)
    · rw [mem_image]
      refine ⟨t % Q, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        refine ⟨Nat.mod_lt t hQpos, ?_⟩
        have ht_eq : t / Q * Q + t % Q = t := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        rw [ht_eq]
        simp only [G, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ hQpos, ?_, ?_⟩
        · have hmodQ : (M * (t + 1) - 1) % Q % p = (M * (t + 1) - 1) % p :=
            Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero d))
          rw [hmodQ]
          have hge1 : i + 1 ≤ M * (t + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
          have hsub_add : M * (t + 1) - 1 = (M * (t + 1) - 1 - i) + i := by omega
          have hmod_i : (M * (t + 1) - 1) % p = i := by
            conv_lhs => rw [hsub_add]
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · intro r hr
          rw [mem_Icc] at hr
          rw [mod_pow_div_mod hp_pos hr.2]
          exact hdig r
      · rw [Nat.mul_comm, Nat.div_add_mod]
  have hblock_card : ∀ b ∈ range B,
      (((range Q).filter (fun u => (M * (b * Q + u + 1) - 1) % Q ∈ G)).image (fun u => b * Q + u)).card ≤ G.card := by
    intro b _
    let F := (range Q).filter (fun u => (M * (b * Q + u + 1) - 1) % Q ∈ G)
    let g : ℕ → ℕ := fun u => (M * (b * Q + u + 1) - 1) % Q
    have hinj : Set.InjOn g (F : Set ℕ) := by
      intro u1 hu1 u2 hu2 heq
      dsimp only [g] at heq
      have hu1lt : u1 < Q := mem_range.mp (mem_filter.mp hu1).1
      have hu2lt : u2 < Q := mem_range.mp (mem_filter.mp hu2).1
      have hpos1 : 1 ≤ M * (b * Q + u1 + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
      have hpos2 : 1 ≤ M * (b * Q + u2 + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
      have hmodM : (M * (b * Q + u1 + 1)) % Q = (M * (b * Q + u2 + 1)) % Q := by
        have h1 : M * (b * Q + u1 + 1) = (M * (b * Q + u1 + 1) - 1) + 1 := by omega
        have h2 : M * (b * Q + u2 + 1) = (M * (b * Q + u2 + 1) - 1) + 1 := by omega
        rw [h1, h2]
        conv_lhs => rw [Nat.add_mod, heq]
        conv_rhs => rw [Nat.add_mod]
      have hsymm : ∀ x y, x < Q → y < Q → x ≤ y →
          (M * (b * Q + x + 1)) % Q = (M * (b * Q + y + 1)) % Q → x = y := by
        intro x y hx hy hxy hm
        have hsub_dvd : Q ∣ M * (b * Q + y + 1) - M * (b * Q + x + 1) := by
          have h1 : M * (b * Q + x + 1) ≤ M * (b * Q + y + 1) := Nat.mul_le_mul_left M (by omega)
          have h2 : (M * (b * Q + y + 1) - M * (b * Q + x + 1)) % Q = 0 := by
            have hd1 := Nat.div_add_mod (M * (b * Q + x + 1)) Q
            have hd2 := Nat.div_add_mod (M * (b * Q + y + 1)) Q
            have hqle : M * (b * Q + x + 1) / Q ≤ M * (b * Q + y + 1) / Q :=
              Nat.div_le_div_right h1
            have hdiff : M * (b * Q + y + 1) - M * (b * Q + x + 1) =
                Q * (M * (b * Q + y + 1) / Q - M * (b * Q + x + 1) / Q) := by
              rw [Nat.mul_sub_left_distrib]
              omega
            rw [hdiff, Nat.mul_mod_right]
          exact Nat.dvd_of_mod_eq_zero h2
        have hfac : M * (b * Q + y + 1) - M * (b * Q + x + 1) = M * (y - x) := by
          rw [← Nat.mul_sub_left_distrib]
          congr 1; omega
        rw [hfac] at hsub_dvd
        have hdvd_diff : Q ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hsub_dvd
        rcases hdvd_diff with ⟨c, hc⟩
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero] at hc; omega
        · have hge : Q ≤ Q * c := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero hc0)
          omega
      rcases le_total u1 u2 with hle | hle
      · exact hsymm u1 u2 hu1lt hu2lt hle hmodM
      · exact (hsymm u2 u1 hu2lt hu1lt hle hmodM.symm).symm
    have himg : F.image g ⊆ G := by
      intro x hx
      rcases mem_image.mp hx with ⟨u, hu, rfl⟩
      exact (mem_filter.mp hu).2
    calc (F.image (fun u => b * Q + u)).card ≤ F.card := card_image_le
      _ = (F.image g).card := (card_image_of_injOn hinj).symm
      _ ≤ G.card := card_le_card himg
  have hS_le : S.card ≤ B * G.card := by
    calc S.card ≤ ((range B).biUnion _).card := card_le_card hS_sub
      _ ≤ ∑ b ∈ range B, _ := card_biUnion_le
      _ ≤ ∑ _b ∈ range B, G.card := sum_le_sum hblock_card
      _ = B * G.card := by simp
  have hBQ_le : B * Q ≤ 2 * T := by
    have hdiv1 : 1 ≤ T / Q := Nat.div_pos hQT hQpos
    have hle1 : B ≤ 2 * (T / Q) := by dsimp only [B]; omega
    calc B * Q ≤ (2 * (T / Q)) * Q := Nat.mul_le_mul_right Q hle1
      _ = 2 * (Q * (T / Q)) := by ring
      _ ≤ 2 * T := Nat.mul_le_mul_left 2 (Nat.mul_div_le T Q)
  have hG_le : G.card ≤ (k + 1) * ((p + 1) / 2) ^ d := card_good_residues p k hp_pos hkp d
  have hhalf_le : (((p + 1) / 2 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * (p : ℚ) := by
    have hnat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have hQrat : (3 : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast hnat
    linarith
  have hG_rat : (G.card : ℚ) ≤ ((k : ℚ) + 1) * ((2 / 3 : ℚ) ^ d * (p : ℚ) ^ d) := by
    have h1 : (G.card : ℚ) ≤ ((k : ℚ) + 1) * (((p + 1) / 2 : ℕ) : ℚ) ^ d := by
      exact_mod_cast hG_le
    have h2 : (((p + 1) / 2 : ℕ) : ℚ) ^ d ≤ ((2 / 3 : ℚ) * (p : ℚ)) ^ d :=
      pow_le_pow_left₀ (by positivity) hhalf_le d
    rw [mul_pow] at h2
    calc (G.card : ℚ) ≤ ((k : ℚ) + 1) * (((p + 1) / 2 : ℕ) : ℚ) ^ d := h1
      _ ≤ ((k : ℚ) + 1) * ((2 / 3 : ℚ) ^ d * (p : ℚ) ^ d) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hB_rat : (B : ℚ) ≤ 2 * (T : ℚ) / (p : ℚ) ^ (d + 1) := by
    have hQrat_pos : (0 : ℚ) < (p : ℚ) ^ (d + 1) := by positivity
    rw [le_div_iff₀ hQrat_pos]
    have h1 : ((B * Q : ℕ) : ℚ) ≤ ((2 * T : ℕ) : ℚ) := by exact_mod_cast hBQ_le
    simpa [Q] using h1
  have hp_ne : (p : ℚ) ≠ 0 := by positivity
  calc (S.card : ℚ) ≤ (B : ℚ) * (G.card : ℚ) := by exact_mod_cast hS_le
    _ ≤ (2 * (T : ℚ) / (p : ℚ) ^ (d + 1)) * (((k : ℚ) + 1) * ((2 / 3 : ℚ) ^ d * (p : ℚ) ^ d)) :=
      mul_le_mul hB_rat hG_rat (by positivity) (by positivity)
    _ = (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) * (1 / (p : ℚ)) := by
      rw [pow_succ]
      field_simp
