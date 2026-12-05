import OMAReductions.R_oeis_a343326_R1

-- Step oeis-a343326.R1.H1
-- Credit: @markgoho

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

def P (n e : ℕ) : Bool := decide (¬ ((n ≤ 400))) || decide (max (e / 16 % 16) 1 ≤ (e % 16) ∧ max (e / 4096) 1 ≤ (e / 256 % 16) ∧ (3 * ((e % 16) ^ 3 + (e / 16 % 16) ^ 3) + ((e / 256 % 16) ^ 3 + (e / 4096) ^ 3)) / 6 = n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hgo0 : goW P 65536 401 93057866568283459952829649858207654985008397622692277705293376912857098876739127360448116976544640744182407508292241484424817018746586381709534837037211635920147835177471974517257107564233461487130785313355106505335125250855331853327460371870377644665457176285074407031010218718668817211717075760075733296713592485952468135869197998529682309379345155448607048904616236239861653194406870342823931017988742970160862091674606667163028926197187244112731085911224627311462295794414317038029552637219218649086974362621732041566071483800551501133426926358015324981457225821690396834643759333190034461752577690091077466477317167249250764313406944842381773986252793236499828512929696775016495952291179549008394892537916022052738258105752852857572556135458411027496458790122763479555028065838270539202371316930261778765031079309599825775289384995172579123996427475795738760609540239735941233539186996248530449883051492360173801733050494165334518057635235422648844459048380647981871491388003188103318622961677239175323703489541684287452095997504858536221168562208522661847691879201841571293885342209874470003191337874212720826514133710113429361698458850795808288509012930061303394230672506712890997524612707324760703468387907778264523961888158885594908595987395720628993892251934545218199406379915676586338760903744612155674876277325078208285650657995441159628976698917555619150144971235945378398426399398895280998677627351746093333854873397258818369595624712658164682473790065382427229207905084545394364692269686310471026422379865309783120612402044465364416473586427059893756021089269696341983392224158814677825550805428928241744701664142620676601649697970495712965296734884440511110393235089997518509779950968884131029440839940733457757147034297942805520030730520139117968366440467213488808805094714667302521371866457444148057159613080210618751062002993680377763551218488346432948932137379703337841645178564317745979429932002386655022481665 0 = true := by
  decide +kernel

theorem ch0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 401) : ∃ e, P n e = true := by
  have := goWS _ _ _ _ _ hgo0 (n - 0) (by omega)
  rwa [show 0 + (n - 0) = n by omega] at this

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a343326_R1.H1 := by
  intro n h0_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    have hc : (0 ≤ n ∧ n < 401) := by omega
    obtain ⟨a, b⟩ := hc
    · exact ch0 n a b
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd h0_ he
  · exact ⟨_, _, _, _, he⟩
