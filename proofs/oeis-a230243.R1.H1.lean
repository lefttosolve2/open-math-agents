import OMAReductions.R_oeis_a230243_R1

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((4 < n) ∧ (n ≤ 1004))) || decide (((e % 278 : ℕ)) < n ∧ ((e % 278 : ℕ)).Prime ∧ (3 * ((e % 278 : ℕ)) + 8).Prime ∧ ((((e % 278 : ℕ)) - 1) * n + 1).Prime)

set_option maxRecDepth 100000 in
theorem hgo : goW P 278 900 78851291183749995527024927568472272611281271530394721224252315546090555456962782472790752100135284063912189821006921388442986093682544304015890944955153683474407252189438344527325806228496100307778304183974961290501265541845948069406895615925984520651410696088972239012125669466468822602915238091733285389960183290474330274002075883018191886992468252912478851756796479707171829532786648744441134817947808701781490625545180035489771368548086461366166696264180635902431713614982437071087099888847311357411519306613573356554484194645567048046751765608533542128430242570337723870350313457414987012408881054630584926933756264715578951329215465526239263375739946289045541220458649523266337323000959738835170779521316764594560990711372980813175911501720135502833082121360327793650562358281853492533264092923248565279064101566322543485037662379486856749036829709867218961114731788004964885471781329692525842102537480884675543971692495599073422276608577177699257232571739946924106111597452279407516790322122741126683445556177907155406779474916741854458696485666639252198309174091921477860271681883288918735845949934086088070754741773996016464038965084688664181488329638549792336808855123270849713076973882345368268895590087104516686772111123904374741793160814489273101965910827711460340362586747375242788481514271783340506404513960606407897299613181215437638797758893448134522260148329013246492464396537851072184411161155541908371652120681263734828989289128971672758370901512390035946616756187246487266474947084665834682422501593982406008922915403718136304100557348060429531914835032673108953708074247075095178818017813181907954226217788748837169010317974796498808287540079706215057306701355061881307635256903698294665055802066666988745331580169565909956721193148666586229067685640238401275604592890498337070864394311624199005746504248036395020150355708628817177746996160028536918795238893155924603856322858599767690921197628034810132299125217891789744895885815754522181643279240448973697171344387243208474002550588923205387683421594945864720198962753073842833636329292830037371206433877457043541627335598791026029288079084253196243166633956413816277055522994008785697758467070327743990196081276693270976465 5 = true ∧ goW P 278 100 1188463712979165160305003567856034334812559759010100036241968250726472081682666415487661817333495408120527189434898102874416002154773144029948475886630667587173129052644814251438726162915349905748608409239609104870096990816437904153840531050993 905 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a230243_R1.H1 := by
  intro n h0_ h1_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 905
    · have := goWS _ _ _ _ _ hgo.1 (n - 5) (by omega)
      rwa [show 5 + (n - 5) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 905) (by omega)
      rwa [show 905 + (n - 905) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_⟩ he
  · exact ⟨_, he⟩
