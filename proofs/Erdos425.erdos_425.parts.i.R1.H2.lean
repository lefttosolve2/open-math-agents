import OMAReductions.R_Erdos425_erdos_425_parts_i_R1
import Mathlib

namespace Erdos425H2

open Filter Finset Real Erdos425

private lemma c_le {n : ℕ} {A : Finset ℕ} (hs : A ⊆ Icc 1 n) (hd : PairProductDistinct A) :
    A.card ≤ pairProductExtremal n := by
  classical exact Nat.le_findGreatest ((card_le_card hs).trans_eq (by simp)) ⟨A, hs, hd, rfl⟩

private lemma pp_eq {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime) (h : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases ha.dvd_mul.1 ⟨b, h.symm⟩ with h1 | h1
  · rcases (Nat.prime_dvd_prime_iff_eq ha hc).1 h1 with rfl
    exact .inl ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos h⟩
  · rcases (Nat.prime_dvd_prime_iff_eq ha hd).1 h1 with rfl
    exact .inr ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos (by linarith)⟩

private lemma pq_step {p q r₁ r₂ r₃ r₄ : ℕ} (hp : p.Prime) (hq : q.Prime) (hr₁ : r₁.Prime)
    (hr₃ : r₃.Prime) (hr₄ : r₄.Prime) (h3 : p ≠ r₃) (h4 : p ≠ r₄)
    (h : p * (r₁ * r₂) = q * (r₃ * r₄)) :
    p = q ∧ ((r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)) := by
  have heq : p = q := by
    rcases hp.dvd_mul.1 ⟨r₁ * r₂, h.symm⟩ with h' | h'
    · exact (Nat.prime_dvd_prime_iff_eq hp hq).1 h'
    · rcases hp.dvd_mul.1 h' with h' | h'
      · exact (h3 ((Nat.prime_dvd_prime_iff_eq hp hr₃).1 h')).elim
      · exact (h4 ((Nat.prime_dvd_prime_iff_eq hp hr₄).1 h')).elim
  subst heq
  exact ⟨rfl, pp_eq hr₁ hr₃ hr₄ (Nat.eq_of_mul_eq_mul_left hp.pos h)⟩

private lemma pq_split {p₁ r₁ p₂ r₂ p₃ r₃ p₄ r₄ : ℕ}
    (hp₁ : p₁.Prime) (hr₁ : r₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hr₃ : r₃.Prime) (hp₄ : p₄.Prime) (hr₄ : r₄.Prime)
    (h13 : p₁ ≠ r₃) (h14 : p₁ ≠ r₄) (h23 : p₂ ≠ r₃) (h24 : p₂ ≠ r₄)
    (h : (p₁ * r₁) * (p₂ * r₂) = (p₃ * r₃) * (p₄ * r₄)) :
    ((p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃)) ∧
      ((r₁ = r₃ ∧ r₂ = r₄) ∨ (r₁ = r₄ ∧ r₂ = r₃)) := by
  have h1 : p₁ ∣ p₃ * p₄ := by
    have hd : p₁ ∣ (p₃ * p₄) * (r₃ * r₄) := ⟨p₂ * (r₁ * r₂), by linarith⟩
    rcases hp₁.dvd_mul.1 hd with h' | h'
    · exact h'
    · rcases hp₁.dvd_mul.1 h' with h' | h'
      · exact (h13 ((Nat.prime_dvd_prime_iff_eq hp₁ hr₃).1 h')).elim
      · exact (h14 ((Nat.prime_dvd_prime_iff_eq hp₁ hr₄).1 h')).elim
  rcases hp₁.dvd_mul.1 h1 with h3 | h4
  · rcases (Nat.prime_dvd_prime_iff_eq hp₁ hp₃).1 h3 with rfl
    have ⟨h2, hr⟩ := pq_step (r₂ := r₂) hp₂ hp₄ hr₁ hr₃ hr₄ h23 h24 (Nat.eq_of_mul_eq_mul_left hp₁.pos (by linarith))
    exact ⟨.inl ⟨rfl, h2⟩, hr⟩
  · rcases (Nat.prime_dvd_prime_iff_eq hp₁ hp₄).1 h4 with rfl
    have ⟨h2, hr⟩ := pq_step (r₂ := r₂) hp₂ hp₃ hr₁ hr₃ hr₄ h23 h24 (Nat.eq_of_mul_eq_mul_left hp₁.pos (by linarith))
    exact ⟨.inr ⟨rfl, h2⟩, hr⟩

private lemma c4 {q : ℕ} [Fact q.Prime] {a₁ b₁ x₁ a₂ b₂ x₂ : ZMod q}
    (h1 : a₁ * x₁ + b₁ = a₂ * x₁ + b₂) (h2 : a₁ * x₂ + b₁ = a₂ * x₂ + b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ x₁ = x₂ := by
  have hm : (a₁ - a₂) * (x₁ - x₂) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 hm with ha | hx
  · rcases sub_eq_zero.1 ha with rfl
    exact .inl ⟨rfl, add_left_cancel h1⟩
  · exact .inr (sub_eq_zero.1 hx)

private theorem aff_lb {n q : ℕ} (hq : q.Prime)
    (h2q : 2 * q ^ 2 ≤ Nat.primeCounting (Nat.sqrt n)) :
    Nat.primeCounting n + q ^ 3 ≤ pairProductExtremal n + Nat.primeCounting (Nat.sqrt n) := by
  have : Fact q.Prime := ⟨hq⟩
  set m := Nat.sqrt n
  let S := Nat.primesLE m
  have hSc := Nat.primesLE_card_eq_primeCounting m
  let I := Bool × ZMod q × ZMod q
  have hIc : Fintype.card I = 2 * q ^ 2 := by simp [I, Fintype.card_prod, ZMod.card, sq]
  have hle : Fintype.card I ≤ S.card := by dsimp [S]; omega
  let eI := Fintype.equivFin I
  let eS := S.equivFin
  let φ : I → ℕ := fun z => (eS.symm (Fin.castLE hle (eI z))).1
  have hφi : Function.Injective φ := fun _ _ h =>
    eI.injective (Fin.castLE_injective hle (eS.symm.injective (Subtype.ext h)))
  have hφm : ∀ z, φ z ∈ S := fun z => (eS.symm (Fin.castLE hle (eI z))).2
  let p (x y : ZMod q) := φ (false, x, y)
  let r (a b : ZMod q) := φ (true, a, b)
  have hpp : ∀ x y, (p x y).Prime := fun x y => Nat.prime_of_mem_primesLE (hφm (false, x, y))
  have hrp : ∀ a b, (r a b).Prime := fun a b => Nat.prime_of_mem_primesLE (hφm (true, a, b))
  have hpl : ∀ x y, p x y ≤ m := fun x y => Nat.le_of_mem_primesLE (hφm (false, x, y))
  have hrl : ∀ a b, r a b ≤ m := fun a b => Nat.le_of_mem_primesLE (hφm (true, a, b))
  have hpr : ∀ x y a b, p x y ≠ r a b := fun _ _ _ _ h => Bool.noConfusion (congrArg Prod.fst (hφi h))
  have hpi : ∀ {x₁ y₁ x₂ y₂}, p x₁ y₁ = p x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := fun h => let e := hφi h; ⟨congrArg (·.2.1) e, congrArg (·.2.2) e⟩
  have hri : ∀ {a₁ b₁ a₂ b₂}, r a₁ b₁ = r a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun h => let e := hφi h; ⟨congrArg (·.2.1) e, congrArg (·.2.2) e⟩
  let g : ZMod q × ZMod q × ZMod q → ℕ := fun t => p t.2.2 (t.1 * t.2.2 + t.2.1) * r t.1 t.2.1
  have hgi : Function.Injective g := by
    rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩ h
    rcases pp_eq (hpp _ _) (hpp _ _) (hrp _ _) h with ⟨hp, hr⟩ | ⟨hp, _⟩
    · obtain ⟨rfl, _⟩ := hpi hp
      obtain ⟨rfl, rfl⟩ := hri hr
      rfl
    · exact (hpr _ _ _ _ hp).elim
  let L := Nat.primesLE n \ S
  let B := univ.image g
  let A := L ∪ B
  have hL : ∀ {s}, s ∈ L → s.Prime ∧ m < s ∧ s ≤ n := fun hs => by
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hs
    exact ⟨hs.1.2, by by_contra h; exact hs.2 ⟨Nat.le_of_not_lt h, hs.1.2⟩, hs.1.1⟩
  have hLB : ∀ {s u}, s ∈ L → u ∈ B → ¬ s ∣ u := fun hs hu hd => by
    obtain ⟨hp, hm, _⟩ := hL hs
    rcases mem_image.1 hu with ⟨⟨a, b, x⟩, _, rfl⟩
    rcases hp.dvd_mul.1 hd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp (hpp x (a * x + b))).1 h1
      have := hpl x (a * x + b); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (hrp a b)).1 h2
      have := hrl a b; omega
  have hdisj : Disjoint L B := disjoint_left.2 fun _ hs hu => hLB hs hu dvd_rfl
  have hAs : A ⊆ Icc 1 n := fun u hu => by
    rw [mem_Icc]
    rcases mem_union.1 hu with h | h
    · exact ⟨(hL h).1.one_le, (hL h).2.2⟩
    · rcases mem_image.1 h with ⟨⟨a, b, x⟩, _, rfl⟩
      exact ⟨Nat.mul_pos (hpp _ _).pos (hrp _ _).pos,
        (Nat.mul_le_mul (hpl _ _) (hrl _ _)).trans (Nat.sqrt_le n)⟩
  have hLA : ∀ {u w}, u ∈ L → w ∈ A → u ∣ w → u = w := fun hu hw hd => by
    rcases mem_union.1 hw with hw | hw
    · exact (Nat.prime_dvd_prime_iff_eq (hL hu).1 (hL hw).1).1 hd
    · exact (hLB hu hw hd).elim
  have hLc : ∀ {u v w z}, u ∈ L → w ∈ A → z ∈ A → u * v = w * z →
      (u = w ∧ v = z) ∨ (u = z ∧ v = w) := fun hu hw hz he => by
    rcases (hL hu).1.dvd_mul.1 ⟨_, he.symm⟩ with hd | hd
    · rcases hLA hu hw hd with rfl; exact .inl ⟨rfl, Nat.eq_of_mul_eq_mul_left (hL hu).1.pos he⟩
    · rcases hLA hu hz hd with rfl; exact .inr ⟨rfl, Nat.eq_of_mul_eq_mul_left (hL hu).1.pos (by linarith)⟩
  have hpu : ∀ {u v w z}, u ∈ A → v ∈ A → w ∈ A → z ∈ A → u * v = w * z →
      (u = w ∧ v = z) ∨ (u = z ∧ v = w) := fun {u v w z} hu hv hw hz he => by
    rcases mem_union.1 hu with hu | hu
    · exact hLc hu hw hz he
    · rcases mem_union.1 hv with hv | hv
      · rcases hLc (v := u) hv hw hz (Nat.mul_comm u v ▸ he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
      · rcases mem_union.1 hw with hw | hw
        · rcases hLc hw (mem_union_right _ hu) (mem_union_right _ hv) he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨rfl, rfl⟩
        · rcases mem_union.1 hz with hz | hz
          · rcases hLc (v := w) hz (mem_union_right _ hu) (mem_union_right _ hv) (Nat.mul_comm w z ▸ he.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact .inr ⟨h1.symm, h2.symm⟩
            · exact .inl ⟨h2.symm, h1.symm⟩
          · rcases mem_image.1 hu with ⟨⟨a₁, b₁, x₁⟩, _, rfl⟩
            rcases mem_image.1 hv with ⟨⟨a₂, b₂, x₂⟩, _, rfl⟩
            rcases mem_image.1 hw with ⟨⟨a₃, b₃, x₃⟩, _, rfl⟩
            rcases mem_image.1 hz with ⟨⟨a₄, b₄, x₄⟩, _, rfl⟩
            dsimp only [g] at he ⊢
            rcases pq_split (hpp _ _) (hrp _ _) (hpp _ _) (hpp _ _) (hrp _ _) (hpp _ _) (hrp _ _)
                (hpr _ _ _ _) (hpr _ _ _ _) (hpr _ _ _ _) (hpr _ _ _ _) he with
                ⟨⟨hp13, hp24⟩ | ⟨hp14, hp23⟩, ⟨hr13, hr24⟩ | ⟨hr14, hr23⟩⟩
            · exact .inl ⟨by rw [hp13, hr13], by rw [hp24, hr24]⟩
            · obtain ⟨rfl, hy13⟩ := hpi hp13
              obtain ⟨rfl, hy24⟩ := hpi hp24
              obtain ⟨rfl, rfl⟩ := hri hr14
              obtain ⟨rfl, rfl⟩ := hri hr23
              rcases c4 hy13 hy24.symm with ⟨rfl, rfl⟩ | rfl
              · exact .inl ⟨rfl, rfl⟩
              · exact .inr ⟨by rw [hy13], by rw [hy24]⟩
            · obtain ⟨rfl, hy14⟩ := hpi hp14
              obtain ⟨rfl, hy23⟩ := hpi hp23
              obtain ⟨rfl, rfl⟩ := hri hr13
              obtain ⟨rfl, rfl⟩ := hri hr24
              rcases c4 hy14 hy23.symm with ⟨rfl, rfl⟩ | rfl
              · exact .inr ⟨rfl, rfl⟩
              · exact .inl ⟨by rw [hy14], by rw [hy23]⟩
            · exact .inr ⟨by rw [hp14, hr14], by rw [hp23, hr23]⟩
  have hAd : PairProductDistinct A := fun _ _ _ _ hu hv hw hz huv hwz he => by
    rcases hpu hu hv hw hz he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  have hLc' : L.card + m.primesLE.card = n.primesLE.card := card_sdiff_add_card_eq_card (Nat.primesLE_mono (Nat.sqrt_le_self n))
  have hBc : B.card = q ^ 3 := by
    rw [card_image_of_injective _ hgi, card_univ]
    simp [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]
  have hAc : A.card = L.card + q ^ 3 := by rw [card_union_of_disjoint hdisj, hBc]
  have hAle := c_le hAs hAd
  have hnc := Nat.primesLE_card_eq_primeCounting n
  have hmc := Nat.primesLE_card_eq_primeCounting m
  omega

private lemma pi_le (m : ℕ) : Nat.primeCounting m ≤ m := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  exact (card_filter_le _ _).trans_eq (by simp)

private lemma ex_q {M : ℕ} (hM : 8 ≤ M) : ∃ q, q.Prime ∧ 2 * q ^ 2 ≤ M ∧ M ≤ 8 * q ^ 2 := by
  set K := Nat.sqrt (M / 2)
  have hK : 2 ≤ K := Nat.le_sqrt.2 (by omega)
  obtain ⟨q, hqp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (K / 2) (by omega)
  refine ⟨q, hqp, ?_, ?_⟩
  · have := Nat.pow_le_pow_left (show q ≤ K by omega) 2
    have := Nat.sqrt_le (M / 2)
    have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
    nlinarith
  · have : M / 2 < (K + 1) * (K + 1) := Nat.lt_succ_sqrt _
    have : K + 1 ≤ 2 * q := by omega
    have : M ≤ 2 * (M / 2) + 1 := by omega
    nlinarith

private lemma ev_pi : ∀ᶠ n : ℕ in atTop,
    (Real.log 2 / 2) * Real.sqrt n / Real.log n ≤ (Nat.primeCounting (Nat.sqrt n) : ℝ) := by
  have ho : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x) := by
      simpa using isLittleO_log_rpow_atTop (zero_lt_one (α := ℝ))
    refine (h1.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id)).trans_isBigO
      (Asymptotics.IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    change ‖x + 1‖ ≤ 2 * ‖x‖
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; linarith
  have hs : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨⌈max b 0⌉₊ ^ 2, fun n hn =>
      ((le_max_left b 0).trans (Nat.le_ceil _)).trans
        (by exact_mod_cast Nat.le_sqrt.2 (by simpa [sq] using hn))⟩
  filter_upwards [eventually_ge_atTop 4,
    hs.eventually (ho.bound (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))))] with n hn hl
  set m := Nat.sqrt n
  have hm2 : 2 ≤ m := Nat.le_sqrt.2 (by omega)
  have hm0 : (0 : ℝ) < m := by positivity
  have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hms : (m : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : m ^ 2 ≤ n))
  have hs2 : Real.sqrt n ≤ 2 * m := by
    rw [Real.sqrt_le_left (by positivity)]
    have : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
    have : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast (show n ≤ 4 * m ^ 2 by nlinarith)
    linarith
  have hlm' : Real.log m ≤ Real.log n / 2 :=
    (Real.log_le_log hm0 hms).trans_eq (Real.log_sqrt (by positivity))
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))),
    Real.norm_of_nonneg (by positivity)] at hl
  calc
    (Real.log 2 / 2) * Real.sqrt n / Real.log n
        ≤ (Real.log 2 / 2) * (2 * m) / Real.log n := by gcongr
    _ = ((Real.log 2 / 2) * m) / (Real.log n / 2) := by ring
    _ ≤ ((Real.log 2 / 2) * m) / Real.log m := div_le_div_of_nonneg_left (by positivity) hlm hlm'
    _ ≤ (m * Real.log 2 - Real.log (m + 1)) / Real.log m := div_le_div_of_nonneg_right (by linarith) hlm.le
    _ ≤ Nat.primeCounting m := by simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.pi_ge m

private theorem h2_proof : OMA.R_Erdos425_erdos_425_parts_i_R1.H2 := by
  let A := Real.log 2 / 16
  have hA : 0 < A := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let c := (1 / 2 : ℝ) * A ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  have he1 := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 2) (by norm_num : (0 : ℝ) < 1 / 4)).bound hc)
  have he2 := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hA)
  filter_upwards [eventually_ge_atTop 4, ev_pi, he1, he2] with n hn hpi herr hbig
  have hn0 : (0 : ℝ) < n := by positivity
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set m := Nat.sqrt n
  have hpi8 : 8 ≤ Nat.primeCounting m := by
    rw [Real.norm_of_nonneg hln.le, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
      ← Real.sqrt_eq_rpow] at hbig
    have h8 : (8 : ℝ) ≤ (Real.log 2 / 2) * Real.sqrt n / Real.log n := (le_div_iff₀ hln).2 (by dsimp [A] at hbig; linarith)
    exact_mod_cast h8.trans hpi
  obtain ⟨q, hqp, h2q, h8q⟩ := ex_q hpi8
  have hcomb : (q : ℝ) ^ 3 - Nat.primeCounting m ≤ pairProductExtremal n - Nat.primeCounting n := by
    have : (Nat.primeCounting n : ℝ) + (q : ℝ) ^ 3 ≤ pairProductExtremal n + Nat.primeCounting m := by
      exact_mod_cast aff_lb hqp h2q
    linarith
  set D := (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)
  have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos hn0 _) (Real.rpow_pos_of_pos hln _)
  have hDe : (Real.sqrt n / Real.log n) ^ ((3 : ℝ) / 2) = D := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hn0.le _) hln.le,
      ← Real.rpow_mul hn0.le, div_eq_mul_inv, ← Real.rpow_neg hln.le]
    norm_num [D]
  have hq2 : A * (Real.sqrt n / Real.log n) ≤ (q : ℝ) ^ 2 := by
    have : (Nat.primeCounting m : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by exact_mod_cast h8q
    dsimp [A]; linarith [show Real.log 2 / 16 * (Real.sqrt n / Real.log n) = Real.log 2 / 2 * Real.sqrt n / Real.log n / 8 by ring]
  have hq3 : 2 * c * D ≤ (q : ℝ) ^ 3 := by
    have hp := Real.rpow_le_rpow (by positivity) hq2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hA.le (by positivity), hDe] at hp
    have hqr : ((q : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (q : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
      norm_num
    rw [hqr] at hp
    have h2c : 2 * c = A ^ ((3 : ℝ) / 2) := by dsimp [c]; ring
    rwa [h2c]
  have hpe : (Nat.primeCounting m : ℝ) ≤ c * D := by
    have hle1 : (Nat.primeCounting m : ℝ) ≤ Real.sqrt n :=
      (Nat.cast_le.2 (pi_le m)).trans
        ((Real.le_sqrt (by positivity) (by positivity)).2
          (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : m ^ 2 ≤ n)))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hln.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at herr
    have hm := mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg hn0.le ((1 : ℝ) / 2))
    have h34 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hle2 : Real.sqrt n ≤ c * D := by
      rw [Real.sqrt_eq_rpow]
      have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hln ((3 : ℝ) / 2))).2 (hm.trans_eq (by rw [← mul_assoc, mul_comm ((n : ℝ) ^ _), mul_assoc, h34]))
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hln.le]; norm_num [D]
    exact hle1.trans hle2
  rw [le_div_iff₀ hD0]
  linarith

end Erdos425H2

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R1.H2 :=
  Erdos425H2.h2_proof
