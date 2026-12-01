import OMAReductions.R_oeis_a325116_R1
import Mathlib

namespace A7A325116

lemma tau1 (p e : ℕ) (hp : p.Prime) : (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma cert (M r B t i d a b : ℕ) (hM : M = d * a) (hr : r + i = d * b)
    (hd : (2 * d).divisors.card = 12) (hB : 2 * d ≤ B) (ha : 0 < a) (ht : B < t)
    (hp : (a * t + b).Prime) : (2 * (M * t + r + i)).divisors.card = 24 := by
  have e : 2 * (M * t + r + i) = (2 * d) * (a * t + b) := by
    rw [add_assoc, hr, hM]; ring
  have hd0 : 0 < 2 * d := by
    rcases Nat.eq_zero_or_pos (2 * d) with h | h
    · rw [h] at hd; simp at hd
    · exact h
  have hnd : ¬ (a * t + b) ∣ 2 * d := by
    intro h
    have h1 := Nat.le_of_dvd hd0 h
    have h2 : t ≤ a * t := Nat.le_mul_of_pos_left t ha
    omega
  have hcop : Nat.Coprime (2 * d) (a * t + b) :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  rw [e, Nat.Coprime.card_divisors_mul hcop, hd, Nat.Prime.divisors hp,
    Finset.card_pair hp.one_lt.ne]

lemma adm (a b : Fin 15 → ℕ) (M : ℕ) (haM : ∀ i, a i ∣ M) (hb : ∀ i, Nat.Coprime (b i) M)
    (hsmall : ∀ p, p.Prime → p ≤ 15 → p ∣ M) :
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i : Fin 15, ¬ p ∣ (a i * t + b i) := by
  intro p hp
  by_cases hpM : p ∣ M
  · refine ⟨0, fun i hdiv => ?_⟩
    simp only [mul_zero, zero_add] at hdiv
    have h1 : p ∣ Nat.gcd (b i) M := Nat.dvd_gcd hdiv hpM
    rw [Nat.Coprime.gcd_eq_one (hb i)] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · by_contra hcon
    push_neg at hcon
    choose g hg using hcon
    obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range 16)
        (t := (Finset.univ : Finset (Fin 15))) (f := g) (by simp) (by intro x _; simp)
    have key : ∀ u v : ℕ, u < v → v < 16 → g u = g v → False := by
      intro u v huv hv hguv
      obtain ⟨c, rfl⟩ : ∃ c, v = u + c := ⟨v - u, by omega⟩
      have d1 := hg u
      have d2 := hg (u + c)
      rw [← hguv] at d2
      have e : a (g u) * (u + c) + b (g u) = (a (g u) * u + b (g u)) + a (g u) * c := by ring
      rw [e] at d2
      have d3 : p ∣ a (g u) * c := (Nat.dvd_add_right d1).mp d2
      rcases (Nat.Prime.dvd_mul hp).mp d3 with h | h
      · exact hpM (h.trans (haM _))
      · have hle : p ≤ c := Nat.le_of_dvd (by omega) h
        exact hpM (hsmall p hp (by omega))
    simp only [Finset.mem_range] at ht1 ht2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key t1 t2 h ht2 heq
    · exact key t2 t1 h ht1 heq.symm

end A7A325116

open A7A325116 in
theorem OMA.solution : OMA.R_oeis_a325116_R1.H2 := by
  refine ⟨![2729272309288359214016778516364593375195379229721123919926684000, 65672328861516901548334603793537900039551486857091467962659818000, 1541387200578569859497983778400056709597390368069747287642332000, 791716409052731535332700501288762461587926258221602697105398917000, 2580515230955032618558371937201941930028550954819166780968253600, 47382475114788613080693466361213727448464979561943618556462000, 2553237545991071868850418171315546772119084949921857663333724000, 61426273116160205327537107858610880640442554517193312706453364250, 34215835205160066352913827186549158003799934328904798434326964000, 950059690863277842399240601546514953905511509865923236526478700400, 1601494112822292255547407880339127303318837180197656745282596000, 2536649228008039807046744219152318317654445113561560795282517000, 73648038051416887007693069887326740612830349602009553219106876000, 56327649655925563778611102858489028887678548015766199794060002000, 60003769949259653204162564308200944457190200623110941254303917920],
    ![807179368274046379163376438904939495201617992183631624490445627, 19422521066557295708762995740747196194448149060768813489755123693, 455863617050774232740421835027001414114460910300885028097654193, 234149281746829620488976115319007865233069352565935140404270102299, 763184621356800935953204178495634508681801420767194663155611017, 14013316370174965566913383879473677194984916183795322321152741, 755117275184615814530425526425179893253650156084714239411782109, 18166754618288505037937802050612679199117449768046691927917507937, 10119296690139095243221056604422908941645254132501398624914434193, 280979138096195544586771338382809438279683223079122168485124122759, 473640172101245509782724063127734064639573899667003711555527543, 750211297871650617444209696643314626948246412635605647432691677, 21781328534588801905951266541303057230983195587528850270164660679, 16658842179616336635579328362617160372313234569908428961568623879, 17746050827128139658111874003124806628190519352365610641165734069],
    28501790725898335271977218046395448617165345295977697095794361012000, 8429374142885866337603140151484283148390496692373665054553723682761, 1203052, by norm_num, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · apply adm _ _ 28501790725898335271977218046395448617165345295977697095794361012000
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · intro p hp hp15
      interval_cases p <;> first | exact absurd hp Nat.not_prime_zero | exact absurd hp Nat.not_prime_one | norm_num
  · intro t ht hprime i
    fin_cases i
    · refine cert _ _ 1203052 t _ 10443 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (0 : Fin 15))
      rw [show (2 * 10443 : ℕ) = 2 ^ 1 * (3 ^ 1 * (59 ^ 2)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 3 1 (by norm_num), tau1 59 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 434 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (1 : Fin 15))
      rw [show (2 * 434 : ℕ) = 2 ^ 2 * (7 ^ 1 * (31 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 2 (by norm_num), tau1 7 1 (by norm_num), tau1 31 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 18491 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (2 : Fin 15))
      rw [show (2 * 18491 : ℕ) = 2 ^ 1 * (11 ^ 1 * (41 ^ 2)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 11 1 (by norm_num), tau1 41 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 36 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (3 : Fin 15))
      rw [show (2 * 36 : ℕ) = 2 ^ 3 * (3 ^ 2) by norm_num, Nat.Coprime.card_divisors_mul, tau1 2 3 (by norm_num), tau1 3 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 11045 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (4 : Fin 15))
      rw [show (2 * 11045 : ℕ) = 2 ^ 1 * (5 ^ 1 * (47 ^ 2)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 5 1 (by norm_num), tau1 47 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 601526 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (5 : Fin 15))
      rw [show (2 * 601526 : ℕ) = 2 ^ 2 * (67 ^ 3) by norm_num, Nat.Coprime.card_divisors_mul, tau1 2 2 (by norm_num), tau1 67 3 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 11163 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (6 : Fin 15))
      rw [show (2 * 11163 : ℕ) = 2 ^ 1 * (3 ^ 1 * (61 ^ 2)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 3 1 (by norm_num), tau1 61 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 464 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (7 : Fin 15))
      rw [show (2 * 464 : ℕ) = 2 ^ 5 * (29 ^ 1) by norm_num, Nat.Coprime.card_divisors_mul, tau1 2 5 (by norm_num), tau1 29 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 833 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (8 : Fin 15))
      rw [show (2 * 833 : ℕ) = 2 ^ 1 * (7 ^ 2 * (17 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 7 2 (by norm_num), tau1 17 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 30 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (9 : Fin 15))
      rw [show (2 * 30 : ℕ) = 2 ^ 2 * (3 ^ 1 * (5 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 2 (by norm_num), tau1 3 1 (by norm_num), tau1 5 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 17797 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (10 : Fin 15))
      rw [show (2 * 17797 : ℕ) = 2 ^ 1 * (13 ^ 1 * (37 ^ 2)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 13 1 (by norm_num), tau1 37 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 11236 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (11 : Fin 15))
      rw [show (2 * 11236 : ℕ) = 2 ^ 3 * (53 ^ 2) by norm_num, Nat.Coprime.card_divisors_mul, tau1 2 3 (by norm_num), tau1 53 2 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 387 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (12 : Fin 15))
      rw [show (2 * 387 : ℕ) = 2 ^ 1 * (3 ^ 2 * (43 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 3 2 (by norm_num), tau1 43 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 506 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (13 : Fin 15))
      rw [show (2 * 506 : ℕ) = 2 ^ 2 * (11 ^ 1 * (23 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 2 (by norm_num), tau1 11 1 (by norm_num), tau1 23 1 (by norm_num)]
      all_goals norm_num
    · refine cert _ _ 1203052 t _ 475 _ _ (by decide) (by decide) ?_ (by norm_num) (by decide) ht (hprime (14 : Fin 15))
      rw [show (2 * 475 : ℕ) = 2 ^ 1 * (5 ^ 2 * (19 ^ 1)) by norm_num, Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, tau1 2 1 (by norm_num), tau1 5 2 (by norm_num), tau1 19 1 (by norm_num)]
      all_goals norm_num
