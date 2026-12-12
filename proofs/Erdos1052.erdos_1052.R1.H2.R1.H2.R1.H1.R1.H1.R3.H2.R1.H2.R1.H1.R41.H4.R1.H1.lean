import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41_H4_R1

-- Credit: @billylubanski
namespace ForcedUnitaryPrime

/-! Lucas certificates for the three larger primes used below. -/
lemma residue_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))

lemma prime_278872587757 : Nat.Prime 278872587757 := by
  refine lucas_primality 278872587757 (2 : ZMod 278872587757) ?_ (fun q hq hd => ?_)
  · rw [show 278872587757 - 1 = 278872587756 from by norm_num]
    reduce_mod_char
  · have fac : 278872587757 - 1 = [2 ^ 2, 3 ^ 2, 7 ^ 1, 17 ^ 1, 103 ^ 1, 613 ^ 1, 1031 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 2 = 139436293878 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 139436293878 = ((278872587756 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 3 = 92957529252 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 92957529252 = ((89388173911 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 7 = 39838941108 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 39838941108 = ((163425672914 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 17 = 16404269868 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 16404269868 = ((156049903856 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 103 = 2707500852 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 2707500852 = ((60554767979 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 613 = 454930812 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 454930812 = ((262988688338 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (278872587757 - 1) / 1031 = 270487476 from by norm_num]
      have hr : (2 : ZMod 278872587757) ^ 270487476 = ((43765791808 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)

lemma prime_1168602335431 : Nat.Prime 1168602335431 := by
  refine lucas_primality 1168602335431 (12 : ZMod 1168602335431) ?_ (fun q hq hd => ?_)
  · rw [show 1168602335431 - 1 = 1168602335430 from by norm_num]
    reduce_mod_char
  · have fac : 1168602335431 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 31 ^ 1, 83 ^ 1, 1423 ^ 1, 10639 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 2 = 584301167715 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 584301167715 = ((1168602335430 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 3 = 389534111810 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 389534111810 = ((597535390237 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 5 = 233720467086 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 233720467086 = ((824310540175 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 31 = 37696849530 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 37696849530 = ((1032855861720 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 83 = 14079546210 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 14079546210 = ((927837287568 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 1423 = 821224410 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 821224410 = ((880474866416 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (1168602335431 - 1) / 10639 = 109841370 from by norm_num]
      have hr : (12 : ZMod 1168602335431) ^ 109841370 = ((703507523957 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)

lemma prime_22318364151844200756591470395612513 : Nat.Prime 22318364151844200756591470395612513 := by
  refine lucas_primality 22318364151844200756591470395612513 (5 : ZMod 22318364151844200756591470395612513) ?_ (fun q hq hd => ?_)
  · rw [show 22318364151844200756591470395612513 - 1 = 22318364151844200756591470395612512 from by norm_num]
    reduce_mod_char
  · have fac : 22318364151844200756591470395612513 - 1 = [2 ^ 5, 3 ^ 1, 149 ^ 1, 337 ^ 1, 14207 ^ 1, 278872587757 ^ 1, 1168602335431 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 2 = 11159182075922100378295735197806256 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 11159182075922100378295735197806256 = ((22318364151844200756591470395612512 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 3 = 7439454717281400252197156798537504 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 7439454717281400252197156798537504 = ((16120194218963975438360061067704281 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 149 = 149787678871437588970412552990688 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 149787678871437588970412552990688 = ((17727650573080220247234841690537743 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 337 = 66226599857104453283654214823776 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 66226599857104453283654214823776 = ((14142860832863148598162246267765078 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 14207 = 1570941377619779035446714323616 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 1570941377619779035446714323616 = ((4138787541800125569920333499105966 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq prime_278872587757).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 278872587757 = 80030684734390807701216 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 80030684734390807701216 = ((22317176965801134341491628790221195 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)
    · have hqf := (Nat.prime_dvd_prime_iff_eq hq prime_1168602335431).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (22318364151844200756591470395612513 - 1) / 1168602335431 = 19098339507949739317152 from by norm_num]
      have hr : (5 : ZMod 22318364151844200756591470395612513) ^ 19098339507949739317152 = ((20092143533897465529693118766447749 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact residue_ne_one (by decide)


lemma incompatible {S : Finset ℕ} (h4 : 4 ≤ S.card) (h1 : 4229 ∈ S)
    (h2 : 28097 ∈ S) (h3 : 137089 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) : False := by
  let f (z : ℕ) : ℚ := (z + 1 : ℚ) / (z - 2 - (S.card : ℚ))
  let g (z : ℕ) : ℚ := (z + 1 : ℚ) / (z - 6)
  let T : Finset ℕ := {4229, 28097, 137089}
  have hs : T ⊆ S := by simpa [T,Finset.insert_subset_iff] using And.intro h1 ⟨h2,h3⟩
  have hc : (4 : ℚ) ≤ S.card := by exact_mod_cast h4
  have den (z : ℕ) (h : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z h
    linarith
  have onele (z : ℕ) (h : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (den z h)).2
    linarith
  have hg (z : ℕ) (h : z ∈ T) : g z ≤ f z := by
    apply div_le_div_of_nonneg_left (by positivity) (den z (hs h))
    linarith
  have ha : ∏ z ∈ T, g z ≤ ∏ z ∈ T, f z := by
    apply Finset.prod_le_prod _ hg
    intro z hz'
    have ht := den z (hs hz')
    apply div_nonneg (by positivity)
    linarith
  have hb : ∏ z ∈ T, f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le hs
      (fun z h => (by norm_num : (0:ℚ) ≤ 1).trans (onele z (hs h)))
      (fun z h _ => onele z h)
  have hc' := ha.trans (hb.trans hu)
  norm_num [T,g,Finset.prod_insert] at hc'

lemma forced_valuation {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (product_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h17 : ¬ 17 ∣ n) (hr : 137089 ∈ S) (he : n.factorization 137089 % 16 = 8)
    (hm : 2794657 ∈ S ∨ 1397329 ∈ S) (primeQ : Nat.Prime 22318364151844200756591470395612513) :
    22318364151844200756591470395612513 ∈ S ∧ Even (n.factorization 22318364151844200756591470395612513) ∧
      n.factorization 22318364151844200756591470395612513 % 16 ≠ 8 := by
  have factor (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ^ n.factorization p + 1 ∣ 2*n := by
    rw [← product_eq, add_comm]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
  have lift8 (x e : ℕ) (h : e % 16 = 8) : x ^ 8 + 1 ∣ x ^ e + 1 := by
    have ee : e = 8 * (2 * (e / 16) + 1) := by omega
    have od : Odd (2*(e/16)+1) := ⟨e/16,rfl⟩
    rw [show x ^ e = (x ^ 8) ^ (2 * (e / 16) + 1) by conv_lhs => rw [ee, pow_mul]]
    exact
      (show (x ^ 8 + 1) ∣ (x ^ 8) ^ (2 * (e / 16) + 1) + 1 from
        by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (x ^ 8) 1)
  have rr := (hS _).mp hr
  have rd : 137089 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans rr.2.2
  have qd : 22318364151844200756591470395612513 ∣ n := by
    apply (primeQ.dvd_mul.mp _).resolve_left (by decide : ¬ 22318364151844200756591470395612513 ∣ 2)
    exact (by decide : 22318364151844200756591470395612513 ∣ 137089 ^ 8 + 1).trans ((lift8 _ _ he).trans (factor _ rr.1 rd))
  have h9 : ¬ 9 ∣ n := by
    intro h
    have h3 := (hS 3).mpr ⟨by decide,by decide,h⟩
    exact (by decide : ¬128 ≤ 3) (hz 3 h3).1
  have force (p : ℕ) (hp : p.Prime) (hp2 : ¬ p ∣ 2) (hd : p ∣ n) (h9p : 9 ∣ p+1) : p ∈ S := by
    have pos := (hp.pow_dvd_iff_le_factorization hn (k := 1)).mp (by simpa only [pow_one] using hd)
    apply (hS p).mpr
    refine ⟨hp,fun eq => hp2 ⟨1, by simpa only [Nat.mul_one] using eq.symm⟩, (hp.pow_dvd_iff_le_factorization hn).mpr ?_⟩
    by_contra! h
    have he1 : n.factorization p = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) pos
    have hd2 := factor p hp hd
    rw [he1,pow_one] at hd2
    exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left (h9p.trans hd2))
  have qe : Even (n.factorization 22318364151844200756591470395612513) := by
    by_contra h
    have odd := Nat.not_even_iff_odd.mp h
    have hd : 22318364151844200756591470395612513+1 ∣ 2*n := by
      apply dvd_trans _ (factor _ primeQ qd)
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 22318364151844200756591470395612513 1
    have push (p : ℕ) (hp : p.Prime) (h2 : ¬ p ∣ 2) (hv : p ∣ 22318364151844200756591470395612513+1) (hw : 9 ∣ p+1) : p ∈ S :=
      force p hp h2 ((hp.dvd_mul.mp (hv.trans hd)).resolve_left h2) hw
    have h1 := push 4229 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := push 28097 (by norm_num) (by decide) (by decide) (by decide)
    have c4 : 4 ≤ S.card := by
      rcases hm with hm|hm
      · have sub : ({4229,28097,137089,2794657} : Finset ℕ) ⊆ S := by
          simpa [Finset.insert_subset_iff] using And.intro h1 ⟨h2,hr,hm⟩
        exact (by decide : 4 ≤ ({4229,28097,137089,2794657} : Finset ℕ).card).trans (Finset.card_le_card sub)
      · have sub : ({4229,28097,137089,1397329} : Finset ℕ) ⊆ S := by
          simpa [Finset.insert_subset_iff] using And.intro h1 ⟨h2,hr,hm⟩
        exact (by decide : 4 ≤ ({4229,28097,137089,1397329} : Finset ℕ).card).trans (Finset.card_le_card sub)
    exact incompatible c4 h1 h2 hr (fun z h => (hz z h).2) hu
  have pos := (primeQ.pow_dvd_iff_le_factorization hn (k := 1)).mp (by simpa only [pow_one] using qd)
  refine ⟨(hS _).mpr ⟨primeQ,by decide,(primeQ.pow_dvd_iff_le_factorization hn).mpr ?_⟩, qe, ?_⟩
  · obtain ⟨t,ht⟩ := qe
    exact (show ∀ a b : ℕ, 1 ≤ a → a = b+b → 2 ≤ a from by omega) _ _ pos ht
  · intro he8
    have bad := (by decide : 17 ∣ 22318364151844200756591470395612513 ^ 8 + 1).trans ((lift8 _ _ he8).trans (factor _ primeQ qd))
    exact h17 (((by decide : Nat.Prime 17).dvd_mul.mp bad).resolve_left (by decide))

end ForcedUnitaryPrime

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41_H4_R1.H1 := by
  intro n S hn hp hS hz hu h17 hr he hm
  exact ForcedUnitaryPrime.forced_valuation hn hp hS hz hu h17 hr he hm
    ForcedUnitaryPrime.prime_22318364151844200756591470395612513

