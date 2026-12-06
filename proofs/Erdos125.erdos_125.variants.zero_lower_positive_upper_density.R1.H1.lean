import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1

open Nat Pointwise

namespace OMA.E125Low

def A : Set ℕ := {x : ℕ | (digits 3 x).toFinset ⊆ {0, 1}}
def B : Set ℕ := {x : ℕ | (digits 4 x).toFinset ⊆ {0, 1}}

lemma log_ratio_approximation (Q : ℕ) (hQ : Q > 0) :
  ∃ (k m : ℕ), 0 < m ∧ m ≤ Q ∧ |(m : ℝ) * (Real.log 4) - (k : ℝ) * (Real.log 3)| ≤ (Real.log 3) / ((Q : ℝ) + 1) := by
  show∃ R M,_ ∧_ ∧abs ((Nat.cast M) *_ -Nat.cast R * _)≤_ /(id @_+1)
  by_cases h: ( Finset.Icc (1) Q).image (@ fun and : ℕ =>⌊↑ and*Real.log 04/.log (3)*( Q+1)⌋% ( Q+1))=.range ↑(Q + 1)
  · rcases(h▸ Finset.card_image_le).not_gt (by·norm_num [Q.succ_sub_one, Finset.card_image_of_injective, Nat.cast_injective])
  by_cases h: ( Finset.Icc (1) Q).image ↑(fun (n : ℕ)=>⌊↑ (n : ℕ) *Real.log @4/.log (3)*( Q+1)⌋%(Q+1))=.range @(Q+1)\{0}
  · refine(Finset.mem_image.1 (h.ge (by·norm_num[hQ.ne']: (Q: Int) ∈ _) ) ).elim fun and x =>⟨(⌊↑and*Real.log @4/.log (3)*(Q + 1)⌋/(Q+1)+1).toNat, and,?_⟩
    refine and_assoc.mp ⟨ Finset.mem_Icc.mp (x.1), (.trans (by rw [←Int.cast_natCast (Int.toNat _),Int.toNat_of_nonneg (by positivity),Int.cast_add]) ? _)⟩
    have:=Int.mul_ediv_add_emod ⌊↑and*Real.log 4/.log (3)*(Q+1)⌋ (Q+1)
    push_cast[id,x,comm.trans Int.floor_eq_iff] at this⊢
    use abs_sub_le_iff.2 (by repeat use(le_div_iff₀ (by positivity)).2 (by nlinarith only[ (by positivity:Real.log (3) > 0), this, mul_div_cancel₀ (and*.log @4: ℝ) (by norm_num:Real.log (3)≠0)]))
  convert (by_contra fun and=>h (Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun and j=> _) (( Finset.card_image_of_injOn fun and _ _ _ _=>le_antisymm (not_lt.1 _) (not_lt.1 _)).ge.trans' _) ) )
  · simp_all-contextual
    use⟨ _,Int.toNat_le.2 (Int.le_of_lt_add_one.comp (Int.emod_lt_of_pos _) (by valid)),Int.toNat_of_nonneg ((Int.emod_nonneg _) (nofun))⟩,fun⟨A, B⟩=>(j.elim (and A.natAbs _)).asymm ?_
    simp_all[mul_assoc, sub_mul,mul_comm (A : ℝ),Q.cast_add_one_pos, Nat.cast_natAbs A, sub_lt_iff_lt_add',abs_of_nonneg,nonneg_of_mul_nonneg_right (B.subst (by positivity)),div_mul_eq_mul_div,Int.floor_eq_iff,Real.log_pos,le_div_iff₀]
    exact (abs_of_nonneg (by nlinarith only[B.1])).trans_lt ((lt_div_iff₀ (by positivity)).2 (by linear_combination(div_lt_iff₀ (by positivity)).1 B.2))
  · use(Int.ModEq.symm (by assumption)).dvd.elim fun a s H=>‹¬∃ R M,_› ⟨a.toNat, and-by assumption,?_⟩
    norm_num[abs_le, H, sub_eq_iff_eq_add',Int.floor_eq_iff, H.le,(mod_cast a.toNat_of_nonneg (nonneg_of_mul_nonneg_right (s▸sub_nonneg.2 (by gcongr)) (by valid)):(a.toNat: ℝ) = a)] at ( s)‹and ∈_›⊢
    field_simp at(s)⊢
    refine ⟨by valid,s.imp (by linear_combination.+Int.sub_floor_div_mul_lt (↑‹ℕ›*.log 4*(Q+1): ℝ) (by positivity:Real.log (3)>0)) @?_⟩
    use (by linear_combination.+Int.sub_floor_div_mul_nonneg (‹ℕ›*.log 4*(Q+1): ℝ) (by positivity:Real.log (3)>0))
  · refine (Int.ModEq.dvd (by assumption)).elim fun a s H=>‹¬∃ R M,_› ⟨a.toNat,by assumption-and,?_⟩
    norm_num[abs_le, H, sub_eq_iff_eq_add',Int.floor_eq_iff, H.le,(mod_cast a.toNat_of_nonneg (nonneg_of_mul_nonneg_right (s▸sub_nonneg.2 (by gcongr)) (by valid)):(a.toNat: ℝ) = a),div_mul_eq_mul_div] at ( s)⊢
    use le_add_right (Finset.mem_Icc.1 (by valid)).2, sub_le_iff_le_add'.1 ((le_div_iff₀ (by positivity)).2 ? _),(sub_le_iff_le_add.mp.comp (le_div_iff₀ (by((positivity)))).2) ?_
    · linear_combination(le_div_iff₀ (by positivity)).1 (s.1)+Int.sub_floor_div_mul_lt (and*.log 4*(Q+1): ℝ) (by positivity:Real.log (3) > 0)
    · linear_combination(div_lt_iff₀ (by positivity)).1 (s.2)+Int.sub_floor_div_mul_nonneg (and*.log 4*(Q+1): ℝ) (by positivity:Real.log (3) > 0)
  · norm_num[Q.succ_sub_one,Q.succ_pos,Finset.card_sdiff, Finset.card_image_of_injective,Nat.cast_injective]

lemma A_max_bound (k a : ℕ) (ha : a ∈ A) (hak : a < 3^k) : a ≤ (3^k - 1) / 2 := by
  rw [←not_lt, OMA.E125Low.A,Nat.div_lt_iff_lt_mul (by decide)]at*
  use not_lt.2 (Nat.le_sub_one_of_lt (k.rec (by aesop) ?_ a ha hak))
  use fun and A B R M=>match B with|0=>by valid | S+1=>by cases show(S+1)%3=0 ∨(S+1)%3=1by simp_all[ Finset.insert_subset_iff] with use (by valid ∘@A ((S+1)/3)) (by simp_all[ Finset.insert_subset_iff])

lemma B_max_bound (m b : ℕ) (hb : b ∈ B) (hbm : b < 4^m) : b ≤ (4^m - 1) / 3 := by
  rewrite[B,Nat.le_div_iff_mul_le (by decide),Nat.le_sub_one_iff_lt (by valid)]at*
  induction m generalizing b with|zero=>omega| succ=>_
  use not_le.1 fun and=>absurd (‹∀ _ _ __, _› (b/4) (by simp_all[ (by valid:b>0), Finset.insert_subset_iff])) (by cases show b%4=0 ∨b%4=1by simp_all[ (by valid:b>0), Finset.insert_subset_iff] with valid)

lemma A_decomp_div (k a : ℕ) (ha : a ∈ A) : a / 3^k ∈ A := by
  norm_num [ OMA.E125Low.A]at*
  use k.strongRec (fun A B R M=>match A with|0=> R.div_one.symm▸M | S+1=>? _) a ha
  exact (pow_succ' (3) _)▸ R.div_div_eq_div_mul _ _▸ (B S (by constructor) _) ↑(.trans (by cases R.eq_zero_or_pos with norm_num[*]) M)

lemma A_decomp_mod (k a : ℕ) (ha : a ∈ A) : a % 3^k ∈ A := by
  norm_num[ OMA.E125Low.A]at*
  use k.strongRec ↑?_ a ha
  use fun and A B R=>match and with|0=>B.mod_one.symm▸by bound | S+1=>pow_succ' (3) S▸Nat.mod_mul▸ if a: B%3=0 then(? _)else(? _)
  · refine (by cases B/3%_ with(norm_num[a, Finset.insert_subset_iff]) ∘ A S (by constructor) (B/3)) (.trans (by cases B.eq_zero_or_pos with norm_num [ *]) R)
  · simp_all-contextual[mul_add, S|>.lt_succ,B.mod_lt,B.pos_of_ne_zero (a.comp (by rw [.])), Finset.insert_subset_iff,Nat.add_mul_div_left,pos_iff_ne_zero.eq]

lemma B_decomp_div (m b : ℕ) (hb : b ∈ B) : b / 4^m ∈ B := by
  change b ∈{s |_}at@@hb⊢
  exact (Set.mem_setOf.mpr) (m.rec (b.div_one.symm▸hb) fun and=>.trans (b.div_div_eq_div_mul (4^ _) 4▸by cases b/_ with cases b with norm_num[ Finset.insert_subset_insert_iff]))

lemma B_decomp_mod (m b : ℕ) (hb : b ∈ B) : b % 4^m ∈ B := by
  change b ∈{s |_} at hb⊢
  use m.strongRec ?_ b hb.out
  use fun and A B R=>match and with|0=>by norm_num[B.mod_one] | S+1=>pow_succ' 4 S▸Nat.mod_mul▸ if a: B%4=0 then(? _)else(? _)
  · refine Set.mem_setOf.2 (.trans (by cases B/4%_ with norm_num[a, Finset.insert_subset_iff]) ( Finset.insert_subset (by decide: 0 ∈ _) (A S (by constructor) (B/4) ((.trans (by cases B with norm_num) R)))))
  · simp_all-contextual[B.mod_lt,B.pos_of_ne_zero (a.comp (by rw [.])), Finset.insert_subset_iff,Nat.add_mul_div_left _,pos_iff_ne_zero.eq]

lemma density_step (k m N_0 : ℕ) (hN0 : 0 < N_0)
    (h_frac : ((((3^k - 1)/2 + (4^m - 1)/3 + |(3^k : ℤ) - 4^m|.toNat * N_0 : ℕ) : ℝ) + 1) / (min (3^k) (4^m) : ℝ) ≤ 14 / 15) :
    (((A + B) ∩ {x | x < min (3^k) (4^m) * N_0}).ncard : ℝ) / ((min (3^k) (4^m) * N_0 : ℕ) : ℝ) ≤
    (((A + B) ∩ {x | x < N_0}).ncard : ℝ) / (N_0 : ℝ) * (14 / 15) := by
  let C := (3^k - 1)/2 + (4^m - 1)/3 + |(3^k : ℤ) - 4^m|.toNat * N_0
  let f (p : ℕ × ℕ) : ℕ := min (3^k) (4^m) * p.1 + p.2
  have hsub : (A + B) ∩ {x | x < min (3^k) (4^m) * N_0} ⊆ f '' (((A + B) ∩ {x | x < N_0}) ×ˢ {c : ℕ | c ≤ C}) := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hlt⟩
    let sc := if 3^k ≤ 4^m then (4^m - 3^k) * (b / 4^m) + a % 3^k + b % 4^m else (3^k - 4^m) * (a / 3^k) + a % 3^k + b % 4^m
    have hsum : a + b = min (3^k) (4^m) * (a / 3^k + b / 4^m) + sc := by
      have hae := Nat.div_add_mod a (3^k); have hbe := Nat.div_add_mod b (4^m); dsimp [sc]; split_ifs with h
      · rw [min_eq_left h, Nat.mul_add]
        have : 3^k * (b / 4^m) + (4^m - 3^k) * (b / 4^m) = 4^m * (b / 4^m) := by rw [← Nat.add_mul, Nat.add_sub_of_le h]
        omega
      · rw [min_eq_right (by omega), Nat.mul_add]
        have : 4^m * (a / 3^k) + (3^k - 4^m) * (a / 3^k) = 3^k * (a / 3^k) := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega
    dsimp at hlt
    have hy : a / 3^k + b / 4^m < N_0 := Nat.lt_of_mul_lt_mul_left (by omega : min (3^k) (4^m) * (a / 3^k + b / 4^m) < min (3^k) (4^m) * N_0)
    have hsc : sc ≤ C := by
      have hab := A_max_bound k _ (A_decomp_mod k a ha) (Nat.mod_lt _ (by positivity))
      have hbb := B_max_bound m _ (B_decomp_mod m b hb) (Nat.mod_lt _ (by positivity))
      dsimp [sc, C]; split_ifs with h
      · have habs : |(3^k : ℤ) - 4^m|.toNat = 4^m - 3^k :=
          (.trans (by rw [← abs_sub_comm, abs_of_nonneg (sub_nonneg_of_le (by exact_mod_cast h))]) (by norm_cast))
        rw [habs]; have := Nat.mul_le_mul_left (4^m - 3^k) ((Nat.le_add_left _ _).trans hy.le); omega
      · have habs : |(3^k : ℤ) - 4^m|.toNat = 3^k - 4^m := by
          have h1 : (3^k : ℤ) - 4^m = ((3^k - 4^m : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [h1, abs_of_nonneg (Nat.cast_nonneg _), Int.toNat_natCast]
        rw [habs]; have := Nat.mul_le_mul_left (3^k - 4^m) ((Nat.le_add_right _ _).trans hy.le); omega
    exact ⟨(a / 3^k + b / 4^m, sc), ⟨⟨⟨_, A_decomp_div k a ha, _, B_decomp_div m b hb, rfl⟩, hy⟩, hsc⟩, hsum.symm⟩
  have hfp : (((A + B) ∩ {x | x < N_0}) ×ˢ {c : ℕ | c ≤ C}).Finite := (Set.toFinite _).prod (Set.finite_le_nat C)
  have hnc : (((A + B) ∩ {x | x < min (3^k) (4^m) * N_0}).ncard : ℝ) ≤ (((A + B) ∩ {x | x < N_0}).ncard : ℝ) * (C + 1) := by
    have h1 := (Set.ncard_le_ncard hsub (hfp.image f)).trans (Set.ncard_image_le hfp)
    rw [Set.ncard_prod, show {c : ℕ | c ≤ C}.ncard = C + 1 by norm_num [Set.Iic_def, Set.ncard_eq_toFinset_card']] at h1
    exact_mod_cast h1
  have hpos : (0 : ℝ) < ((min (3^k) (4^m) * N_0 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (lt_min (by positivity) (by positivity)) hN0)
  calc _ ≤ (((A + B) ∩ {x | x < N_0}).ncard : ℝ) * (C + 1) / ((min (3^k) (4^m) * N_0 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnc hpos.le
    _ = (((A + B) ∩ {x | x < N_0}).ncard : ℝ) / N_0 * ((C + 1 : ℝ) / min (3^k) (4^m)) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h_frac (by positivity)

lemma ratio_close_of_log_close (k m : ℕ) (ε : ℝ) (hε : ε > 0)
  (h_gap : |(m : ℝ) * Real.log 4 - (k : ℝ) * Real.log 3| < Real.log (1 + ε)) :
  |(4^m : ℝ) / (3^k : ℝ) - 1| < ε := by
  simp_all[abs_sub_lt_iff,←Real.rpow_natCast, sub_lt_iff_lt_add',Real.rpow_def_of_pos, add_pos _,← Real.exp_sub]
  use(Real.lt_log_iff_exp_lt (by bound)).1 (by bound),by_contra fun and=>absurd ((Real.log 4*m-.log (3)*k+.log (1+ε)).add_one_le_exp) ?_
  use Real.exp_add _ _▸((1+ε).exp_log<|by linarith).symm▸by nlinarith

lemma exists_k_m_ratio_close (ε : ℝ) (hε : ε > 0) :
  ∃ k m : ℕ, (3^k : ℝ) > 30 ∧ (4^m : ℝ) > 30 ∧ |(4^m : ℝ) / (3^k : ℝ) - 1| < ε := by
  have h_eps2 : Real.log (1 + ε) > 0 := by apply Real.log_pos (by(linarith ) )
  have h_Q : ∃ Q : ℕ, Q > 0 ∧ Real.log 3 / ((Q : ℝ) + 1) < Real.log (1 + ε) / 10 := by exact ⟨ _, (by·bound), (div_lt_comm₀ (by{positivity}) (by ((positivity)))).mpr.comp (Nat.lt_succ_floor _).trans (lt_add_one _),⟩
  rcases h_Q with ⟨Q, hQ_pos, hQ_bound⟩
  rcases log_ratio_approximation Q hQ_pos with ⟨k, m, hm_pos, hm_le, h_gap⟩
  use 10 * k, 10 * m
  constructor
  · obtain ⟨rfl⟩ :=eq_or_ne k 0
    · norm_num[*, not_le.2.comp (div_lt_self _ _).trans,Real.log_lt_log,Real.log_pos,lt_abs,(le_mul_of_one_le_left _ _).trans_lt',le_of_lt,Nat.succ_le] at h_gap
      cases(h_gap.trans_lt<|div_lt_self (by bound) (by simp_all)).asymm ((lt_of_lt_of_le (by bound) (abs_le.1<|le_mul_of_one_le_left (abs_nonneg _) (by bound)).2))
    · norm_num[pow_mul,(le_self_pow₀ _ _).trans_lt', *]
  · constructor
    · norm_num[pow_mul,(pow_right_mono₀ _ hm_pos).trans_lt']
    · have h_gap_10 : |((10 * m : ℕ) : ℝ) * Real.log 4 - ((10 * k : ℕ) : ℝ) * Real.log 3| < Real.log (1 + ε) := by norm_num[h_gap.trans_lt,abs_mul,mul_assoc,←mul_sub,←lt_div_iff₀', *]
      exact ratio_close_of_log_close (10 * k) (10 * m) ε hε h_gap_10

lemma good_k_m_of_close (N_0 k m : ℕ)
  (h_M : (3^k : ℝ) > 30) (h_M4 : (4^m : ℝ) > 30)
  (h_eps : |(4^m : ℝ) / (3^k : ℝ) - 1| < 1 / (30 * N_0 + 30 : ℝ)) :
  min (3^k) (4^m) > 1 ∧
  ((((3^k - 1)/2 + (4^m - 1)/3 + |(3^k : ℤ) - 4^m|.toNat * N_0 : ℕ) : ℝ) + 1) / (min (3^k) (4^m) : ℝ) ≤ 14 / 15 := by
  cases le_total (3^k : ℤ) (4 ^m)
  · field_simp at@h_eps⊢
    simp_all[abs_sub_comm (3^k : ℝ),abs_div,abs_of_nonneg,(k.rec _ (by valid):2 ∣3^k-1),(m.rec _ (by valid):3 ∣4^m-1),div_mul_eq_mul_div,div_lt_one]
    norm_cast at*
    simp_all[Int.subNatNat_of_lt,h_M.trans',h_M4.trans']
    trans((3^k-1)/2+ (4^m-1)/3+ (4^m-3^k) *N_0+1)*15
    · exact (.trans (by rw [←Int.cast_natCast (Int.toNat _),Int.toNat_of_nonneg (abs_nonneg _)]) ↑(by simp_all[ (by assumption_mod_cast: (4: ℝ)^m≥3^ _),abs_of_nonpos]))
    · nlinarith[show (4^m-3^k: ℝ)*30*(N_0+1)<3^k by simp_all only[←@Nat.cast_lt ℝ,push_cast], (by assumption_mod_cast: (31 : ℝ)≤3^k)]
  · field_simp at@h_eps⊢
    simp_all[abs_sub_comm,abs_div,show((3^k-1)/2+ (4^m-1)/3+ (3^k-4^m) *N_0+1: ℝ)*15≤4^m*14 from _,]
    simp_all[div_mul_eq_mul_div,←geom_sum_mul_of_one_le]
    norm_cast at*
    refine Int.subNatNat_of_le (by valid)▸mod_cast(min_eq_right (by valid)).symm▸⟨by valid,?_⟩
    linarith [geom_sum_mul (3 : ℤ) k,geom_sum_mul (4 : ℤ) m,Nat.cast_lt.1 ((div_lt_one (by bound)).1 h_eps),Nat.sub_add_cancel (by assumption)]

lemma lower_density_zero : (A + B).lowerDensity = 0 := by
  have hmul : ∀ r M : ℕ, ∃ N > M, (((A + B) ∩ {x | x < N}).ncard : ℝ) / N ≤ (14 / 15 : ℝ)^r := by
    intro r; induction r with
    | zero =>
      intro M; refine ⟨M + 1, by omega, ?_⟩
      have hc : ((A + B) ∩ {x | x < M + 1}).ncard ≤ M + 1 :=
        (Nat.card_mono (Set.finite_lt_nat _) fun _ => And.right).trans_eq (Nat.card_eq_fintype_card.trans (Fintype.card_ofFinset _ _ ▸ by simp_all))
      simpa using div_le_one_of_le₀ (Nat.cast_le.2 hc) (by positivity)
    | succ r ih =>
      intro M; obtain ⟨N_0, hN0, hd⟩ := ih M
      obtain ⟨k, m, h3, h4, he⟩ := exists_k_m_ratio_close (1 / (30 * (N_0 : ℝ) + 30)) (by positivity)
      obtain ⟨hmin, hfrac⟩ := good_k_m_of_close N_0 k m h3 h4 he
      refine ⟨min (3^k) (4^m) * N_0, by have := Nat.mul_le_mul_right N_0 (show 2 ≤ min (3^k) (4^m) by omega); omega, ?_⟩
      exact (density_step k m N_0 (by omega) hfrac).trans
        ((mul_le_mul_of_nonneg_right hd (by norm_num)).trans_eq (by rw [pow_succ]))
  have hsp (ε : ℝ) (hε : 0 < ε) (M : ℕ) : ∃ N > M, (((A + B) ∩ {x | x < N}).ncard : ℝ) / N < ε := by
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.1 (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (14 / 15 : ℝ)) (by norm_num) (by norm_num))) ε hε
    have hr : (14 / 15 : ℝ)^R < ε := by simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (14 / 15)^R)] using hR R le_rfl
    obtain ⟨N, hNM, hNd⟩ := hmul R M; exact ⟨N, hNM, hNd.trans_lt hr⟩
  choose R L using fun n => hsp ((1 / 2) ^ n) (by positivity) n
  have hgaps : ∃ N_seq : ℕ → ℕ, Filter.Tendsto N_seq Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k => (((A + B) ∩ {x | x < N_seq k}).ncard : ℝ) / N_seq k) Filter.atTop (nhds 0) :=
    ⟨R, Filter.tendsto_atTop_mono (fun n => (L n).1.le) le_rfl, Metric.tendsto_nhds.2 fun ε hε =>
      ((summable_geometric_two.tendsto_atTop_zero.eventually_lt_const hε).mono fun n hn => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact (L n).2.trans hn)⟩
  simp_all [div_eq_inv_mul, Real.zero_lt_one, Set.lowerDensity, Set.inter_comm]
  refine hgaps.elim fun _ ⟨h1, h2⟩ => Filter.liminf_eq.trans (symm ?_)
  exact (IsGreatest.csSup_eq (by use .of_forall (by bound), fun _ => ge_of_tendsto h2 ∘ h1.eventually)).symm

end OMA.E125Low

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H1 :=
  OMA.E125Low.lower_density_zero
