import OMAStatements.S_mo_207257

/-
Proof for mo-207257: Induction and nonstandard halting times of standard machines
-/

namespace OMA.P_mo_207257

open OMA.S_mo_207257

section ArithModelBasic

private theorem add_zero (M : ArithModel) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem add_le_add_right (M : ArithModel) (a b c : M.Carrier) :
    M.le a b ↔ M.le (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left a b c

private theorem le_add_right (M : ArithModel) (a b : M.Carrier) : M.le a (M.add a b) := by
  have h := (M.add_le_add_left M.zero b a).mp (M.zero_le b)
  rwa [add_zero] at h

private theorem le_succ (M : ArithModel) (a : M.Carrier) : M.le a (M.add a M.one) :=
  le_add_right M a M.one

private theorem lt_succ (M : ArithModel) (a : M.Carrier) : M.lt a (M.add a M.one) := by
  refine ⟨le_succ M a, fun h => ?_⟩
  have h1 : M.add a M.zero = M.add a M.one := (add_zero M a).trans h
  have h2 : M.le (M.add a M.one) (M.add a M.zero) := by rw [h1]; exact M.le_refl _
  have h3 : M.le M.one M.zero := (M.add_le_add_left M.one M.zero a).mpr h2
  exact M.zero_ne_one (M.le_antisymm M.zero M.one (M.zero_le M.one) h3)

private theorem lt_of_lt_of_le (M : ArithModel) {a b c : M.Carrier}
    (h1 : M.lt a b) (h2 : M.le b c) : M.lt a c :=
  ⟨M.le_trans a b c h1.1 h2, fun heq => h1.2 (M.le_antisymm a b h1.1 (heq ▸ h2))⟩

private theorem std_add (M : ArithModel) (m n : Nat) :
    M.std (m + n) = M.add (M.std m) (M.std n) := by
  induction n with
  | zero =>
    change M.std m = M.add (M.std m) M.zero
    rw [add_zero]
  | succ n ih =>
    change M.add (M.std (m + n)) M.one = M.add (M.std m) (M.add (M.std n) M.one)
    rw [ih, M.add_assoc]

private theorem std_mul (M : ArithModel) (m n : Nat) :
    M.std (m * n) = M.mul (M.std m) (M.std n) := by
  induction n with
  | zero =>
    change M.zero = M.mul (M.std m) M.zero
    rw [M.mul_comm, M.zero_mul]
  | succ n ih =>
    rw [Nat.mul_succ, std_add, ih]
    change M.add (M.mul (M.std m) (M.std n)) (M.std m) =
      M.mul (M.std m) (M.add (M.std n) M.one)
    rw [M.left_distrib, M.mul_comm (M.std m) M.one, M.one_mul]

private theorem std_mono (M : ArithModel) {m n : Nat} (h : m ≤ n) :
    M.le (M.std m) (M.std n) := by
  induction h with
  | refl => exact M.le_refl _
  | step _ ih => exact M.le_trans _ _ _ ih (le_succ M _)

private theorem std_strictMono (M : ArithModel) {m n : Nat} (h : m < n) :
    M.lt (M.std m) (M.std n) := by
  have h1 : M.le (M.std (m + 1)) (M.std n) := std_mono M h
  exact lt_of_lt_of_le M (lt_succ M (M.std m)) h1

private theorem std_le_iff (M : ArithModel) (m n : Nat) :
    M.le (M.std m) (M.std n) ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hnot
    have hlt : n < m := Nat.lt_of_not_le hnot
    have hst := std_strictMono M hlt
    exact hst.2 (M.le_antisymm _ _ hst.1 h)
  · exact std_mono M

private theorem std_injective (M : ArithModel) {m n : Nat} (h : M.std m = M.std n) : m = n := by
  have h1 : m ≤ n := (std_le_iff M m n).mp (h ▸ M.le_refl _)
  have h2 : n ≤ m := (std_le_iff M n m).mp (h ▸ M.le_refl _)
  omega

private theorem le_std_iff (M : ArithModel) (x : M.Carrier) (n : Nat) :
    M.le x (M.std n) ↔ ∃ m : Nat, m ≤ n ∧ x = M.std m := by
  constructor
  · intro h
    induction n generalizing x with
    | zero =>
      refine ⟨0, Nat.le_refl 0, M.le_antisymm x M.zero h (M.zero_le x)⟩
    | succ n ih =>
      cases M.zero_or_succ x with
      | inl h0 => exact ⟨0, Nat.zero_le _, h0⟩
      | inr hsucc =>
        rcases hsucc with ⟨y, rfl⟩
        have hy : M.le y (M.std n) := (add_le_add_right M y (M.std n) M.one).mpr h
        rcases ih y hy with ⟨m, hm, rfl⟩
        exact ⟨m + 1, Nat.succ_le_succ hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact std_mono M hm

private theorem std_lt_of_not_std (M : ArithModel) {x : M.Carrier}
    (hx : ¬ ∃ n : Nat, x = M.std n) (n : Nat) : M.lt (M.std n) x := by
  cases M.le_total (M.std n) x with
  | inl hle =>
    exact ⟨hle, fun heq => hx ⟨n, heq.symm⟩⟩
  | inr hge =>
    rcases (le_std_iff M x n).mp hge with ⟨m, _, rfl⟩
    exact (hx ⟨m, rfl⟩).elim

private theorem natModel_std (n : Nat) : natModel.std n = n := by
  induction n with
  | zero => rfl
  | succ n ih => change Nat.add (natModel.std n) 1 = n + 1; rw [ih]

private theorem evalTerm_std (M : ArithModel) {n : Nat} (env : Fin n → Nat) (t : ArithTerm n) :
    evalTerm M (fun i => M.std (env i)) t = M.std (evalTerm natModel env t) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one =>
    change M.one = M.add M.zero M.one
    rw [M.zero_add]
  | add a b iha ihb =>
    change M.add (evalTerm M _ a) (evalTerm M _ b) = M.std (Nat.add (evalTerm natModel env a) (evalTerm natModel env b))
    rw [iha, ihb]; exact (std_add M _ _).symm
  | mul a b iha ihb =>
    change M.mul (evalTerm M _ a) (evalTerm M _ b) = M.std (Nat.mul (evalTerm natModel env a) (evalTerm natModel env b))
    rw [iha, ihb]; exact (std_mul M _ _).symm

private theorem envCons_comp {α β : Type} {n : Nat} (f : α → β) (a : α) (env : Fin n → α) :
    envCons (f a) (fun i => f (env i)) = fun i => f (envCons a env i) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

private theorem evalFormula_bounded_std (M : ArithModel) {n : Nat}
    {φ : ArithFormula n} (hb : IsBounded φ) (env : Fin n → Nat) :
    evalFormula M (fun i => M.std (env i)) φ ↔ evalFormula natModel env φ := by
  induction hb with
  | eq a b =>
    change evalTerm M _ a = evalTerm M _ b ↔ evalTerm natModel env a = evalTerm natModel env b
    rw [evalTerm_std, evalTerm_std]
    exact ⟨std_injective M, fun h => congrArg M.std h⟩
  | le a b =>
    change M.le (evalTerm M _ a) (evalTerm M _ b) ↔ Nat.le (evalTerm natModel env a) (evalTerm natModel env b)
    rw [evalTerm_std, evalTerm_std]
    exact std_le_iff M _ _
  | falsum => exact Iff.rfl
  | imp _ _ ih1 ih2 =>
    change (evalFormula M _ _ → evalFormula M _ _) ↔ (evalFormula natModel env _ → evalFormula natModel env _)
    rw [ih1, ih2]
  | bex t _ ih =>
    change (∃ x : M.Carrier, M.le x (evalTerm M _ t) ∧ evalFormula M (envCons x _) _) ↔
      (∃ x : Nat, x ≤ evalTerm natModel env t ∧ evalFormula natModel (envCons x env) _)
    rw [evalTerm_std]
    constructor
    · rintro ⟨x, hxle, hxφ⟩
      rcases (le_std_iff M x _).mp hxle with ⟨m, hm, rfl⟩
      rw [envCons_comp M.std m env] at hxφ
      exact ⟨m, hm, (ih (envCons m env)).mp hxφ⟩
    · rintro ⟨m, hm, hmφ⟩
      refine ⟨M.std m, std_mono M hm, ?_⟩
      rw [envCons_comp M.std m env]
      exact (ih (envCons m env)).mpr hmφ

private theorem evalTerm_liftAt (M : ArithModel) {n : Nat} (k : Fin (n + 1))
    (env : Fin (n + 1) → M.Carrier) (t : ArithTerm n) :
    evalTerm M env (t.liftAt k) = evalTerm M (fun i => env (k.succAbove i)) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add a b iha ihb =>
    change M.add (evalTerm M env (a.liftAt k)) (evalTerm M env (b.liftAt k)) =
      M.add (evalTerm M _ a) (evalTerm M _ b)
    rw [iha, ihb]
  | mul a b iha ihb =>
    change M.mul (evalTerm M env (a.liftAt k)) (evalTerm M env (b.liftAt k)) =
      M.mul (evalTerm M _ a) (evalTerm M _ b)
    rw [iha, ihb]

private theorem envCons_succAbove {α : Type} {n : Nat} (k : Fin (n + 1)) (x : α)
    (env : Fin (n + 1) → α) :
    (fun i : Fin (n + 1) => envCons x env (k.succ.succAbove i)) =
      envCons x (fun j : Fin n => env (k.succAbove j)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · change envCons x env (k.succ.succAbove 0) = x
    have h0 : k.succ.succAbove 0 = 0 := by
      unfold Fin.succAbove
      split_ifs with h
      · rfl
      · exfalso
        exact h (Nat.zero_lt_succ k.val)
    rw [h0]
    rfl
  · intro j
    change envCons x env (k.succ.succAbove j.succ) = env (k.succAbove j)
    have hs : k.succ.succAbove j.succ = (k.succAbove j).succ := by
      apply Fin.ext
      unfold Fin.succAbove
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have : j.val + 1 < k.val + 1 := h1
        exact h2 (Nat.lt_of_succ_lt_succ this)
      · exfalso
        have : j.val < k.val := h2
        exact h1 (Nat.succ_lt_succ this)
      · rfl
    rw [hs]
    rfl

private theorem evalFormula_liftAt (M : ArithModel) {n : Nat} (φ : ArithFormula n)
    (k : Fin (n + 1)) (env : Fin (n + 1) → M.Carrier) :
    evalFormula M env (φ.liftAt k) ↔ evalFormula M (fun i => env (k.succAbove i)) φ := by
  induction φ with
  | eq a b =>
    change evalTerm M env (a.liftAt k) = evalTerm M env (b.liftAt k) ↔
      evalTerm M _ a = evalTerm M _ b
    rw [evalTerm_liftAt, evalTerm_liftAt]
  | le a b =>
    change M.le (evalTerm M env (a.liftAt k)) (evalTerm M env (b.liftAt k)) ↔
      M.le (evalTerm M _ a) (evalTerm M _ b)
    rw [evalTerm_liftAt, evalTerm_liftAt]
  | falsum => exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    change (evalFormula M env (φ.liftAt k) → evalFormula M env (ψ.liftAt k)) ↔
      (evalFormula M _ φ → evalFormula M _ ψ)
    rw [ih1, ih2]
  | bex t φ ih =>
    change (∃ x, M.le x (evalTerm M env (t.liftAt k)) ∧
        evalFormula M (envCons x env) (φ.liftAt k.succ)) ↔
      (∃ x, M.le x (evalTerm M _ t) ∧ evalFormula M (envCons x _) φ)
    rw [evalTerm_liftAt]
    constructor
    · rintro ⟨x, hle, hφ⟩
      refine ⟨x, hle, ?_⟩
      have h1 := (ih k.succ (envCons x env)).mp hφ
      rwa [envCons_succAbove] at h1
    · rintro ⟨x, hle, hφ⟩
      refine ⟨x, hle, ?_⟩
      apply (ih k.succ (envCons x env)).mpr
      rwa [envCons_succAbove]
  | ex φ ih =>
    change (∃ x, evalFormula M (envCons x env) (φ.liftAt k.succ)) ↔
      (∃ x, evalFormula M (envCons x _) φ)
    constructor
    · rintro ⟨x, hφ⟩
      refine ⟨x, ?_⟩
      have h1 := (ih k.succ (envCons x env)).mp hφ
      rwa [envCons_succAbove] at h1
    · rintro ⟨x, hφ⟩
      refine ⟨x, ?_⟩
      apply (ih k.succ (envCons x env)).mpr
      rwa [envCons_succAbove]

private theorem IsBounded.liftAt {n : Nat} {φ : ArithFormula n} (hb : IsBounded φ)
    (k : Fin (n + 1)) : IsBounded (φ.liftAt k) := by
  induction hb with
  | eq a b => exact .eq (a.liftAt k) (b.liftAt k)
  | le a b => exact .le (a.liftAt k) (b.liftAt k)
  | falsum => exact .falsum
  | imp _ _ ih1 ih2 => exact .imp (ih1 k) (ih2 k)
  | bex t _ ih => exact .bex (t.liftAt k) (ih k.succ)

private theorem IsBounded.not {n : Nat} {φ : ArithFormula n} (hb : IsBounded φ) :
    IsBounded φ.not :=
  .imp hb .falsum

private theorem IsBounded.ball {n : Nat} (t : ArithTerm n) {φ : ArithFormula (n + 1)}
    (hb : IsBounded φ) : IsBounded (ArithFormula.ball t φ) :=
  IsBounded.not (.bex t (IsBounded.not hb))

private theorem shModel_std_val (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H)
    (n : Nat) : ((shModel M H hC).std n).val = M.std n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.add ((shModel M H hC).std n).val M.one = M.add (M.std n) M.one
    rw [ih]

private theorem evalFormula_shModel_std_of_standard (M : ArithModel) (H : HaltingPredicate M)
    (hC : SHClosed M H) (hStd : SHIsStandard M H) {n : Nat} (φ : ArithFormula n)
    (env : Fin n → Nat) :
    evalFormula (shModel M H hC) (fun i => (shModel M H hC).std (env i)) φ ↔
      evalFormula natModel env φ := by
  induction φ with
  | eq a b =>
    change evalTerm (shModel M H hC) _ a = evalTerm (shModel M H hC) _ b ↔
      evalTerm natModel env a = evalTerm natModel env b
    rw [evalTerm_std, evalTerm_std]
    exact ⟨std_injective (shModel M H hC), fun h => congrArg (shModel M H hC).std h⟩
  | le a b =>
    change (shModel M H hC).le (evalTerm (shModel M H hC) _ a) (evalTerm (shModel M H hC) _ b) ↔
      Nat.le (evalTerm natModel env a) (evalTerm natModel env b)
    rw [evalTerm_std, evalTerm_std]
    exact std_le_iff (shModel M H hC) _ _
  | falsum => exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    change (evalFormula (shModel M H hC) _ φ → evalFormula (shModel M H hC) _ ψ) ↔
      (evalFormula natModel env φ → evalFormula natModel env ψ)
    rw [ih1, ih2]
  | bex t φ ih =>
    change (∃ x : (shModel M H hC).Carrier,
        (shModel M H hC).le x (evalTerm (shModel M H hC) _ t) ∧
        evalFormula (shModel M H hC) (envCons x _) φ) ↔
      (∃ x : Nat, x ≤ evalTerm natModel env t ∧ evalFormula natModel (envCons x env) φ)
    rw [evalTerm_std]
    constructor
    · rintro ⟨x, hxle, hxφ⟩
      rcases (le_std_iff (shModel M H hC) x _).mp hxle with ⟨m, hm, rfl⟩
      rw [envCons_comp (shModel M H hC).std m env] at hxφ
      exact ⟨m, hm, (ih (envCons m env)).mp hxφ⟩
    · rintro ⟨m, hm, hmφ⟩
      refine ⟨(shModel M H hC).std m, std_mono (shModel M H hC) hm, ?_⟩
      rw [envCons_comp (shModel M H hC).std m env]
      exact (ih (envCons m env)).mpr hmφ
  | ex φ ih =>
    change (∃ x : (shModel M H hC).Carrier, evalFormula (shModel M H hC) (envCons x _) φ) ↔
      (∃ x : Nat, evalFormula natModel (envCons x env) φ)
    constructor
    · rintro ⟨x, hxφ⟩
      rcases (hStd x.val).mp x.property with ⟨m, hm⟩
      have hx : x = (shModel M H hC).std m := Subtype.ext (by rw [hm, shModel_std_val])
      subst hx
      rw [envCons_comp (shModel M H hC).std m env] at hxφ
      exact ⟨m, (ih (envCons m env)).mp hxφ⟩
    · rintro ⟨m, hmφ⟩
      refine ⟨(shModel M H hC).std m, ?_⟩
      rw [envCons_comp (shModel M H hC).std m env]
      exact (ih (envCons m env)).mpr hmφ

private theorem tauAbsolute_of_standard (M : ArithModel) (H : HaltingPredicate M)
    (hC : SHClosed M H) (hStd : SHIsStandard M H) : TauAbsolute M H hC := by
  intro e s
  rcases (hStd e.val).mp e.property with ⟨me, hme⟩
  rcases (hStd s.val).mp s.property with ⟨ms, hms⟩
  have he : e = (shModel M H hC).std me := Subtype.ext (by rw [hme, shModel_std_val])
  have hs : s = (shModel M H hC).std ms := Subtype.ext (by rw [hms, shModel_std_val])
  subst he; subst hs
  have h1 : env2 ((shModel M H hC).std me) ((shModel M H hC).std ms) =
      fun i => (shModel M H hC).std (env2 me ms i) := by
    funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have h2 : env2 ((shModel M H hC).std me).val ((shModel M H hC).std ms).val =
      fun i => M.std (env2 me ms i) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · exact shModel_std_val M H hC me
    · exact shModel_std_val M H hC ms
  rw [h1, h2, evalFormula_shModel_std_of_standard M H hC hStd H.tau (env2 me ms),
      evalFormula_bounded_std M H.tau_bounded (env2 me ms)]

private theorem satisfiesISigma1_of_standard (M : ArithModel) (H : HaltingPredicate M)
    (hC : SHClosed M H) (hStd : SHIsStandard M H) : SatisfiesISigma1 (shModel M H hC) := by
  intro k φ _ p h0 hstep x
  have hlift : ∀ i : Fin k, ∃ m : Nat, p i = (shModel M H hC).std m := by
    intro i
    rcases (hStd (p i).val).mp (p i).property with ⟨m, hm⟩
    exact ⟨m, Subtype.ext (by rw [hm, shModel_std_val])⟩
  let pn : Fin k → Nat := fun i => Classical.choose (hlift i)
  have hpn : p = fun i => (shModel M H hC).std (pn i) := by
    funext i
    exact Classical.choose_spec (hlift i)
  rcases (hStd x.val).mp x.property with ⟨n, hn⟩
  have hx : x = (shModel M H hC).std n := Subtype.ext (by rw [hn, shModel_std_val])
  subst hx
  clear hn
  rw [hpn, envCons_comp (shModel M H hC).std n pn]
  rw [evalFormula_shModel_std_of_standard M H hC hStd φ (envCons n pn)]
  induction n with
  | zero =>
    rw [← evalFormula_shModel_std_of_standard M H hC hStd φ (envCons 0 pn)]
    rw [← envCons_comp (shModel M H hC).std 0 pn, ← hpn]
    exact h0
  | succ n ih =>
    rw [← evalFormula_shModel_std_of_standard M H hC hStd φ (envCons (n + 1) pn)]
    rw [← envCons_comp (shModel M H hC).std (n + 1) pn, ← hpn]
    have ih' : evalFormula (shModel M H hC) (envCons ((shModel M H hC).std n) p) φ := by
      rw [hpn, envCons_comp (shModel M H hC).std n pn]
      exact (evalFormula_shModel_std_of_standard M H hC hStd φ (envCons n pn)).mpr ih
    exact hstep ((shModel M H hC).std n) ih'

end ArithModelBasic

section OmegaDefinability

private theorem std_mem_SHSet (M : ArithModel) (H : HaltingPredicate M) (n : Nat) :
    SHSet M H (M.std n) := by
  rcases H.realizes_std n with ⟨e, he⟩
  refine ⟨e, ?_⟩
  have h2 : env2 (M.std e) (M.std n) = fun i => M.std (env2 e n i) := by
    funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  rw [h2]
  exact (evalFormula_bounded_std M H.tau_bounded (env2 e n)).mpr he

private theorem exists_unhit_list (R : Nat → Nat → Prop)
    (hfunc : ∀ e s₁ s₂, R e s₁ → R e s₂ → s₁ = s₂) :
    ∀ (m : Nat) (L : List Nat), L.Nodup → m + 1 < L.length →
      ∃ k ∈ L, ∀ e ≤ m, ¬ R e k := by
  intro m
  induction m with
  | zero =>
    intro L hnd hlen
    cases L with
    | nil => simp at hlen
    | cons a L1 =>
      cases L1 with
      | nil => simp at hlen
      | cons b L2 =>
        have hab : a ≠ b := by
          intro h
          have hmem : a ∈ b :: L2 := h ▸ List.mem_cons_self
          exact (List.nodup_cons.mp hnd).1 hmem
        by_cases ha : R 0 a
        · refine ⟨b, List.mem_cons_of_mem a List.mem_cons_self, fun e he hrb => ?_⟩
          have he0 : e = 0 := by omega
          subst he0
          exact hab (hfunc 0 a b ha hrb)
        · refine ⟨a, List.mem_cons_self, fun e he hra => ?_⟩
          have he0 : e = 0 := by omega
          subst he0
          exact ha hra
  | succ m ih =>
    intro L hnd hlen
    by_cases hex : ∃ k₀ ∈ L, R (m + 1) k₀
    · rcases hex with ⟨k₀, hk₀_mem, hk₀_R⟩
      let L' := L.erase k₀
      have hnd' : L'.Nodup := hnd.erase k₀
      have hlen' : m + 1 < L'.length := by
        have h1 : L'.length = L.length - 1 := List.length_erase_of_mem hk₀_mem
        omega
      rcases ih L' hnd' hlen' with ⟨k, hk_mem', hk_avoid⟩
      have hk_mem : k ∈ L := List.mem_of_mem_erase hk_mem'
      have hk_ne : k ≠ k₀ := by
        intro heq
        subst heq
        exact (List.Nodup.not_mem_erase hnd) hk_mem'
      refine ⟨k, hk_mem, fun e he hre => ?_⟩
      cases Nat.lt_or_eq_of_le he with
      | inl hlt => exact hk_avoid e (Nat.lt_succ_iff.mp hlt) hre
      | inr heq =>
        subst heq
        exact hk_ne (hfunc (m + 1) k k₀ hre hk₀_R)
    · rcases ih L hnd (by omega) with ⟨k, hk_mem, hk_avoid⟩
      refine ⟨k, hk_mem, fun e he hre => ?_⟩
      cases Nat.lt_or_eq_of_le he with
      | inl hlt => exact hk_avoid e (Nat.lt_succ_iff.mp hlt) hre
      | inr heq =>
        subst heq
        exact hex ⟨k, hk_mem, hre⟩

private theorem exists_unhit_nat (R : Nat → Nat → Prop)
    (hfunc : ∀ e s₁ s₂, R e s₁ → R e s₂ → s₁ = s₂) (m : Nat) :
    ∃ k : Nat, ∀ e ≤ m, ¬ R e k := by
  rcases exists_unhit_list R hfunc m (List.range (m + 2)) (List.nodup_range)
    (by simp) with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

private theorem omegaDefFormula_isSigma1 {tau : ArithFormula 2} (hb : IsBounded tau) :
    IsSigma1 (omegaDefFormula tau) :=
  .ex (.ofBounded (IsBounded.ball (.var ⟨1, by omega⟩) (IsBounded.not (IsBounded.liftAt hb ⟨2, by omega⟩))))

private theorem eval_omegaDefFormula_iff (M : ArithModel) (H : HaltingPredicate M)
    (hC : SHClosed M H) (hAbs : TauAbsolute M H hC) (x : (shModel M H hC).Carrier) :
    evalFormula (shModel M H hC) (envCons x Fin.elim0) (omegaDefFormula H.tau) ↔
      ∃ n : Nat, x.val = M.std n := by
  have hbody : ∀ s : (shModel M H hC).Carrier,
      evalFormula (shModel M H hC) (envCons s (envCons x Fin.elim0))
        (.ball (.var ⟨1, by omega⟩) (.not (H.tau.liftAt ⟨2, by omega⟩))) ↔
      ∀ e : (shModel M H hC).Carrier,
        M.le e.val x.val → ¬ evalFormula M (env2 e.val s.val) H.tau := by
    intro s
    change ((∃ e : (shModel M H hC).Carrier,
        M.le e.val x.val ∧
        ((evalFormula (shModel M H hC)
            (envCons e (envCons s (envCons x Fin.elim0)))
            (H.tau.liftAt ⟨2, by omega⟩) → False) → False)) → False) ↔ _
    constructor
    · intro h e hle htau
      apply h
      refine ⟨e, hle, fun hnot => hnot ?_⟩
      apply (evalFormula_liftAt (shModel M H hC) H.tau ⟨2, by omega⟩
        (envCons e (envCons s (envCons x Fin.elim0)))).mpr
      have henv : (fun i : Fin 2 =>
          envCons e (envCons s (envCons x Fin.elim0))
            ((⟨2, by omega⟩ : Fin 3).succAbove i)) = env2 e s := by
        funext i
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
      rw [henv]
      exact (hAbs e s).mpr htau
    · intro hall hnot
      rcases hnot with ⟨e, hle, hnn⟩
      apply hnn
      intro hlift
      have h1 := (evalFormula_liftAt (shModel M H hC) H.tau ⟨2, by omega⟩
        (envCons e (envCons s (envCons x Fin.elim0)))).mp hlift
      have henv : (fun i : Fin 2 =>
          envCons e (envCons s (envCons x Fin.elim0))
            ((⟨2, by omega⟩ : Fin 3).succAbove i)) = env2 e s := by
        funext i
        refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
      rw [henv] at h1
      exact hall e hle ((hAbs e s).mp h1)
  change (∃ s : (shModel M H hC).Carrier,
      evalFormula (shModel M H hC) (envCons s (envCons x Fin.elim0))
        (.ball (.var ⟨1, by omega⟩) (.not (H.tau.liftAt ⟨2, by omega⟩)))) ↔ _
  simp_rw [hbody]
  constructor
  · rintro ⟨s, hs⟩
    by_contra hnot
    rcases s.property with ⟨e, he⟩
    have hlt := std_lt_of_not_std M hnot e
    have he_mem : SHSet M H (M.std e) := std_mem_SHSet M H e
    exact hs ⟨M.std e, he_mem⟩ hlt.1 he
  · rintro ⟨m, hm⟩
    let R : Nat → Nat → Prop := fun e k => evalFormula M (env2 (M.std e) (M.std k)) H.tau
    have hfunc : ∀ e s₁ s₂, R e s₁ → R e s₂ → s₁ = s₂ := by
      intro e s₁ s₂ h1 h2
      exact std_injective M (H.functional_in_model (M.std e) (M.std s₁) (M.std s₂) h1 h2)
    rcases exists_unhit_nat R hfunc m with ⟨k, hk⟩
    refine ⟨⟨M.std k, std_mem_SHSet M H k⟩, fun e hle htau => ?_⟩
    rw [hm] at hle
    rcases (le_std_iff M e.val m).mp hle with ⟨e0, he0le, he0eq⟩
    rw [he0eq] at htau
    exact hk e0 he0le htau

private theorem shModel_isigma1_iff_standard (M : ArithModel) (H : HaltingPredicate M)
    (hC : SHClosed M H) (hAbs : TauAbsolute M H hC) :
    SatisfiesISigma1 (shModel M H hC) ↔ SHIsStandard M H := by
  constructor
  · intro hInd s
    constructor
    · intro hs
      have hall : ∀ x : (shModel M H hC).Carrier,
          evalFormula (shModel M H hC) (envCons x Fin.elim0) (omegaDefFormula H.tau) := by
        apply hInd 0 (omegaDefFormula H.tau) (omegaDefFormula_isSigma1 H.tau_bounded) Fin.elim0
        · exact (eval_omegaDefFormula_iff M H hC hAbs (shModel M H hC).zero).mpr ⟨0, rfl⟩
        · intro x hx
          rcases (eval_omegaDefFormula_iff M H hC hAbs x).mp hx with ⟨n, hn⟩
          refine (eval_omegaDefFormula_iff M H hC hAbs ((shModel M H hC).add x (shModel M H hC).one)).mpr
            ⟨n + 1, ?_⟩
          change M.add x.val M.one = M.add (M.std n) M.one
          rw [hn]
      exact (eval_omegaDefFormula_iff M H hC hAbs ⟨s, hs⟩).mp (hall ⟨s, hs⟩)
    · rintro ⟨n, rfl⟩
      exact std_mem_SHSet M H n
  · exact satisfiesISigma1_of_standard M H hC

end OmegaDefinability

section Pi1TruthCharacterization

private def numTerm {n : Nat} : Nat → ArithTerm n
  | 0 => .zero
  | k + 1 => .add (numTerm k) .one

private theorem evalTerm_numTerm (M : ArithModel) {n : Nat} (env : Fin n → M.Carrier) (k : Nat) :
    evalTerm M env (numTerm k) = M.std k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change M.add (evalTerm M env (numTerm k)) M.one = M.add (M.std k) M.one
    rw [ih]

private def substTermAt {n : Nat} (k : Fin (n + 1)) (u : ArithTerm n) :
    ArithTerm (n + 1) → ArithTerm n
  | .var i =>
      if h : i = k then u
      else
        if hlt : i < k then .var ⟨i.val, by have := k.isLt; have : i.val < k.val := hlt; omega⟩
        else .var ⟨i.val - 1, by
          have := i.isLt
          have hne : i.val ≠ k.val := fun hv => h (Fin.ext hv)
          have : ¬ i.val < k.val := hlt
          omega⟩
  | .zero => .zero
  | .one => .one
  | .add a b => .add (substTermAt k u a) (substTermAt k u b)
  | .mul a b => .mul (substTermAt k u a) (substTermAt k u b)

private def substFormulaAt : {n : Nat} → Fin (n + 1) → ArithTerm n → ArithFormula (n + 1) → ArithFormula n
  | _, k, u, .eq a b => .eq (substTermAt k u a) (substTermAt k u b)
  | _, k, u, .le a b => .le (substTermAt k u a) (substTermAt k u b)
  | _, _, _, .falsum => .falsum
  | _, k, u, .imp φ ψ => .imp (substFormulaAt k u φ) (substFormulaAt k u ψ)
  | _, k, u, .bex t φ => .bex (substTermAt k u t) (substFormulaAt k.succ (u.liftAt 0) φ)
  | _, k, u, .ex φ => .ex (substFormulaAt k.succ (u.liftAt 0) φ)

private theorem isBounded_substFormulaAt {n : Nat} {φ : ArithFormula (n + 1)} (hb : IsBounded φ)
    (k : Fin (n + 1)) (u : ArithTerm n) : IsBounded (substFormulaAt k u φ) := by
  match hb with
  | .eq _ _ => simp only [substFormulaAt]; exact .eq _ _
  | .le _ _ => simp only [substFormulaAt]; exact .le _ _
  | .falsum => simp only [substFormulaAt]; exact .falsum
  | .imp h1 h2 => simp only [substFormulaAt]; exact .imp (isBounded_substFormulaAt h1 k u) (isBounded_substFormulaAt h2 k u)
  | .bex _ h1 => simp only [substFormulaAt]; exact .bex _ (isBounded_substFormulaAt h1 k.succ (u.liftAt 0))

private def envInsert {α : Type} {n : Nat} (k : Fin (n + 1)) (v : α) (env : Fin n → α) :
    Fin (n + 1) → α := fun i =>
  if h : i = k then v
  else if hlt : i < k then env ⟨i.val, by have := k.isLt; have : i.val < k.val := hlt; omega⟩
  else env ⟨i.val - 1, by
    have := i.isLt
    have hne : i.val ≠ k.val := fun hv => h (Fin.ext hv)
    have : ¬ i.val < k.val := hlt
    omega⟩

private theorem evalTerm_substTermAt (M : ArithModel) {n : Nat} (k : Fin (n + 1))
    (u : ArithTerm n) (env : Fin n → M.Carrier) (t : ArithTerm (n + 1)) :
    evalTerm M env (substTermAt k u t) =
      evalTerm M (envInsert k (evalTerm M env u) env) t := by
  induction t with
  | var i =>
    change evalTerm M env (substTermAt k u (.var i)) = envInsert k (evalTerm M env u) env i
    simp only [substTermAt, envInsert]
    split_ifs <;> rfl
  | zero => rfl
  | one => rfl
  | add a b iha ihb =>
    change M.add (evalTerm M env (substTermAt k u a)) (evalTerm M env (substTermAt k u b)) =
      M.add (evalTerm M _ a) (evalTerm M _ b)
    rw [iha, ihb]
  | mul a b iha ihb =>
    change M.mul (evalTerm M env (substTermAt k u a)) (evalTerm M env (substTermAt k u b)) =
      M.mul (evalTerm M _ a) (evalTerm M _ b)
    rw [iha, ihb]

private theorem envCons_envInsert {α : Type} {n : Nat} (k : Fin (n + 1)) (x v : α)
    (env : Fin n → α) :
    envCons x (envInsert k v env) = envInsert k.succ v (envCons x env) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · change x = envInsert k.succ v (envCons x env) 0
    simp only [envInsert]
    have hne : (0 : Fin (n + 2)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have hlt : (0 : Fin (n + 2)) < k.succ := Fin.succ_pos k
    rw [dif_neg hne, dif_pos hlt]
    rfl
  · intro j
    change envInsert k v env j = envInsert k.succ v (envCons x env) j.succ
    simp only [envInsert]
    by_cases h1 : j = k
    · have h1s : j.succ = k.succ := congrArg Fin.succ h1
      rw [dif_pos h1, dif_pos h1s]
    · have h1s : j.succ ≠ k.succ := fun h => h1 (Fin.succ_injective _ h)
      rw [dif_neg h1, dif_neg h1s]
      by_cases h2 : j < k
      · have h2s : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr h2
        rw [dif_pos h2, dif_pos h2s]
        rfl
      · have h2s : ¬ j.succ < k.succ := fun h => h2 (Fin.succ_lt_succ_iff.mp h)
        rw [dif_neg h2, dif_neg h2s]
        have hne : j.val ≠ k.val := fun hv => h1 (Fin.ext hv)
        have hnlt : ¬ j.val < k.val := h2
        have hpos : 0 < j.val := by omega
        have heq : (⟨j.succ.val - 1, by have := j.succ.isLt; omega⟩ : Fin (n + 1)) =
            (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n).succ := by
          apply Fin.ext
          change j.val + 1 - 1 = j.val - 1 + 1
          omega
        rw [heq]
        rfl

private theorem evalTerm_liftAt_zero (M : ArithModel) {n : Nat} (x : M.Carrier)
    (env : Fin n → M.Carrier) (u : ArithTerm n) :
    evalTerm M (envCons x env) (u.liftAt 0) = evalTerm M env u := by
  rw [evalTerm_liftAt]
  have h : (fun i : Fin n => envCons x env ((0 : Fin (n + 1)).succAbove i)) = env := by
    funext i
    have h0 : (0 : Fin (n + 1)).succAbove i = i.succ := by
      apply Fin.ext
      unfold Fin.succAbove
      split_ifs with hlt
      · exfalso; exact Nat.not_lt_zero i.val hlt
      · rfl
    rw [h0]
    rfl
  rw [h]

private theorem evalFormula_substFormulaAt (M : ArithModel) {n : Nat} (φ : ArithFormula (n + 1))
    (k : Fin (n + 1)) (u : ArithTerm n) (env : Fin n → M.Carrier) :
    evalFormula M env (substFormulaAt k u φ) ↔
      evalFormula M (envInsert k (evalTerm M env u) env) φ := by
  match φ with
  | .eq a b =>
    simp only [substFormulaAt, evalFormula, evalTerm_substTermAt]
  | .le a b =>
    simp only [substFormulaAt, evalFormula, evalTerm_substTermAt]
  | .falsum =>
    simp only [substFormulaAt, evalFormula]
  | .imp φ ψ =>
    simp only [substFormulaAt, evalFormula]
    rw [evalFormula_substFormulaAt M φ k u env, evalFormula_substFormulaAt M ψ k u env]
  | .bex t φ =>
    simp only [substFormulaAt, evalFormula, evalTerm_substTermAt]
    constructor
    · rintro ⟨x, hle, hφ⟩
      refine ⟨x, hle, ?_⟩
      have h1 := (evalFormula_substFormulaAt M φ k.succ (u.liftAt 0) (envCons x env)).mp hφ
      rw [evalTerm_liftAt_zero, ← envCons_envInsert] at h1
      exact h1
    · rintro ⟨x, hle, hφ⟩
      refine ⟨x, hle, ?_⟩
      apply (evalFormula_substFormulaAt M φ k.succ (u.liftAt 0) (envCons x env)).mpr
      rw [evalTerm_liftAt_zero, ← envCons_envInsert]
      exact hφ
  | .ex φ =>
    simp only [substFormulaAt, evalFormula]
    constructor
    · rintro ⟨x, hφ⟩
      refine ⟨x, ?_⟩
      have h1 := (evalFormula_substFormulaAt M φ k.succ (u.liftAt 0) (envCons x env)).mp hφ
      rw [evalTerm_liftAt_zero, ← envCons_envInsert] at h1
      exact h1
    · rintro ⟨x, hφ⟩
      refine ⟨x, ?_⟩
      apply (evalFormula_substFormulaAt M φ k.succ (u.liftAt 0) (envCons x env)).mpr
      rw [evalTerm_liftAt_zero, ← envCons_envInsert]
      exact hφ

private theorem envInsert_zero_envCons {α : Type} (v s : α) :
    envInsert (0 : Fin 2) v (envCons s Fin.elim0) = env2 v s := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
  · rfl
  · rfl

private theorem evalFormula_all_iff (M : ArithModel) {n : Nat} (env : Fin n → M.Carrier)
    (φ : ArithFormula (n + 1)) :
    evalFormula M env (.all φ) ↔ ∀ x : M.Carrier, evalFormula M (envCons x env) φ := by
  change (¬ ∃ x, ¬ evalFormula M (envCons x env) φ) ↔ ∀ x, evalFormula M (envCons x env) φ
  constructor
  · intro h x
    by_contra hnot
    exact h ⟨x, hnot⟩
  · rintro hall ⟨x, hnot⟩
    exact hnot (hall x)

private theorem shIsStandard_of_truePi1 (M : ArithModel) (H : HaltingPredicate M)
    (hPi1 : SatisfiesTruePi1 M) : SHIsStandard M H := by
  intro s
  constructor
  · rintro ⟨e, he⟩
    by_cases hnat : ∃ n : Nat, evalFormula natModel (env2 e n) H.tau
    · rcases hnat with ⟨n, hn⟩
      have hM : evalFormula M (env2 (M.std e) (M.std n)) H.tau := by
        have h2 : env2 (M.std e) (M.std n) = fun i => M.std (env2 e n i) := by
          funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
        rw [h2]
        exact (evalFormula_bounded_std M H.tau_bounded (env2 e n)).mpr hn
      exact ⟨n, H.functional_in_model (M.std e) s (M.std n) he hM⟩
    · let θ : ArithFormula 1 := .not (substFormulaAt (0 : Fin 2) (numTerm e) H.tau)
      have hθ_bdd : IsBounded θ := IsBounded.not (isBounded_substFormulaAt H.tau_bounded (0 : Fin 2) (numTerm e))
      have hθ_nat : evalFormula natModel Fin.elim0 (.all θ) := by
        rw [evalFormula_all_iff]
        intro n hn
        have h1 := (evalFormula_substFormulaAt natModel H.tau (0 : Fin 2) (numTerm e)
          (envCons n Fin.elim0)).mp hn
        rw [evalTerm_numTerm] at h1
        have h1' : evalFormula natModel (env2 (e : natModel.Carrier) n) H.tau := by
          rw [← envInsert_zero_envCons (α := natModel.Carrier) e n]
          rwa [natModel_std] at h1
        exact hnat ⟨n, h1'⟩
      have hθ_M := hPi1 θ hθ_bdd hθ_nat
      rw [evalFormula_all_iff] at hθ_M
      exfalso
      apply hθ_M s
      apply (evalFormula_substFormulaAt M H.tau (0 : Fin 2) (numTerm e)
        (envCons s Fin.elim0)).mpr
      rw [evalTerm_numTerm, envInsert_zero_envCons]
      exact he
  · rintro ⟨n, rfl⟩
    exact std_mem_SHSet M H n

private theorem shIsStandard_iff_truePi1 (M : ArithModel) (H : HaltingPredicate M)
    (hUniv : IsPi1Universal M H) : SHIsStandard M H ↔ SatisfiesTruePi1 M := by
  constructor
  · intro hStd θ hθ_bdd hθ_nat
    rcases hUniv θ hθ_bdd with ⟨e, he_nat, he_M⟩
    have hno_nat : ∀ s : Nat, ¬ evalFormula natModel (env2 e s) H.tau := he_nat.mp hθ_nat
    apply he_M.mpr
    intro s hs
    rcases (hStd s).mp ⟨e, hs⟩ with ⟨n, rfl⟩
    have h2 : env2 (M.std e) (M.std n) = fun i => M.std (env2 e n i) := by
      funext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    rw [h2] at hs
    exact hno_nat n ((evalFormula_bounded_std M H.tau_bounded (env2 e n)).mp hs)
  · exact shIsStandard_of_truePi1 M H

private theorem shClosed_of_standard (M : ArithModel) (H : HaltingPredicate M)
    (hStd : SHIsStandard M H) : SHClosed M H where
  zero_mem := (hStd M.zero).mpr ⟨0, rfl⟩
  one_mem := (hStd M.one).mpr ⟨1, by change M.one = M.add M.zero M.one; rw [M.zero_add]⟩
  add_mem := fun a b ha hb => by
    rcases (hStd a).mp ha with ⟨m, rfl⟩
    rcases (hStd b).mp hb with ⟨n, rfl⟩
    exact (hStd _).mpr ⟨m + n, (std_add M m n).symm⟩
  mul_mem := fun a b ha hb => by
    rcases (hStd a).mp ha with ⟨m, rfl⟩
    rcases (hStd b).mp hb with ⟨n, rfl⟩
    exact (hStd _).mpr ⟨m * n, (std_mul M m n).symm⟩
  pred_mem := fun a ha hne => by
    rcases (hStd a).mp ha with ⟨m, rfl⟩
    cases m with
    | zero => exact (hne rfl).elim
    | succ m => exact ⟨M.std m, (hStd _).mpr ⟨m, rfl⟩, rfl⟩

end Pi1TruthCharacterization

section UltrapowerModel

open scoped Classical

private noncomputable def hypU : Ultrafilter Nat := Filter.hyperfilter Nat

private def upSetoid : Setoid (Nat → Nat) where
  r f g := {k : Nat | f k = g k} ∈ hypU
  iseqv := {
    refl := fun _ => Filter.mem_of_superset Filter.univ_mem (fun _ _ => rfl)
    symm := fun h => Filter.mem_of_superset h (fun _ hk => hk.symm)
    trans := fun h1 h2 =>
      Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun _ ⟨ha, hb⟩ => ha.trans hb)
  }

private abbrev upCarrier : Type := Quotient upSetoid

private def upMk (f : Nat → Nat) : upCarrier := Quotient.mk upSetoid f

private theorem upMk_eq_iff (f g : Nat → Nat) :
    upMk f = upMk g ↔ {k : Nat | f k = g k} ∈ hypU :=
  Quotient.eq (r := upSetoid)

private def upAdd : upCarrier → upCarrier → upCarrier :=
  Quotient.lift₂ (fun f g => upMk (fun k => f k + g k)) (fun _ _ _ _ hf hg =>
    Quotient.sound (Filter.mem_of_superset (Filter.inter_mem hf hg)
      (fun _ ⟨h1, h2⟩ => congrArg₂ Nat.add h1 h2)))

private def upMul : upCarrier → upCarrier → upCarrier :=
  Quotient.lift₂ (fun f g => upMk (fun k => f k * g k)) (fun _ _ _ _ hf hg =>
    Quotient.sound (Filter.mem_of_superset (Filter.inter_mem hf hg)
      (fun _ ⟨h1, h2⟩ => congrArg₂ Nat.mul h1 h2)))

private def upLe : upCarrier → upCarrier → Prop :=
  Quotient.lift₂ (fun f g => {k : Nat | f k ≤ g k} ∈ hypU) (fun f₁ g₁ f₂ g₂ hf hg => by
    apply propext
    constructor
    · intro h
      exact Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hf hg) h)
        (fun k ⟨⟨h1, h2⟩, h3⟩ => by
          change f₂ k ≤ g₂ k
          change f₁ k = f₂ k at h1
          change g₁ k = g₂ k at h2
          change f₁ k ≤ g₁ k at h3
          rw [← h1, ← h2]; exact h3)
    · intro h
      exact Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hf hg) h)
        (fun k ⟨⟨h1, h2⟩, h3⟩ => by
          change f₁ k ≤ g₁ k
          change f₁ k = f₂ k at h1
          change g₁ k = g₂ k at h2
          change f₂ k ≤ g₂ k at h3
          rw [h1, h2]; exact h3))

private noncomputable def ultrapowerModel : ArithModel where
  Carrier := upCarrier
  zero := upMk (fun _ => 0)
  one := upMk (fun _ => 1)
  add := upAdd
  mul := upMul
  le := upLe
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.add_assoc (f k) (g k) (h k)))
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b (fun f g => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.add_comm (f k) (g k)))
  zero_add := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.zero_add (f k)))
  mul_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.mul_assoc (f k) (g k) (h k)))
  mul_comm := fun a b => by
    refine Quotient.inductionOn₂ a b (fun f g => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.mul_comm (f k) (g k)))
  one_mul := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.one_mul (f k)))
  zero_mul := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.zero_mul (f k)))
  left_distrib := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    exact Quotient.sound (Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.mul_add (f k) (g k) (h k)))
  zero_ne_one := fun h => by
    have hmem : {k : Nat | (0 : Nat) = 1} ∈ hypU := (upMk_eq_iff _ _).mp h
    have hemp : (∅ : Set Nat) ∈ hypU := Filter.mem_of_superset hmem (fun _ hk => by simp at hk)
    exact hypU.empty_notMem hemp
  le_refl := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    exact Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.le_refl (f k))
  le_trans := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h h1 h2 => ?_)
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun _ ⟨ha, hb⟩ => Nat.le_trans ha hb)
  le_antisymm := fun a b => by
    refine Quotient.inductionOn₂ a b (fun f g h1 h2 => ?_)
    exact Quotient.sound (Filter.mem_of_superset (Filter.inter_mem h1 h2)
      (fun _ ⟨ha, hb⟩ => Nat.le_antisymm ha hb))
  le_total := fun a b => by
    refine Quotient.inductionOn₂ a b (fun f g => ?_)
    have huniv : ({k : Nat | f k ≤ g k} ∪ {k : Nat | g k ≤ f k}) ∈ hypU :=
      Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.le_total (f k) (g k))
    exact Ultrafilter.union_mem_iff.mp huniv
  zero_le := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    exact Filter.mem_of_superset Filter.univ_mem (fun k _ => Nat.zero_le (f k))
  add_le_add_left := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    constructor
    · intro hle
      exact Filter.mem_of_superset hle (fun k hk => Nat.add_le_add_left hk (h k))
    · intro hle
      exact Filter.mem_of_superset hle (fun k hk => Nat.le_of_add_le_add_left hk)
  mul_le_mul_of_nonneg_left := fun a b c => by
    refine Quotient.inductionOn₃ a b c (fun f g h hle => ?_)
    exact Filter.mem_of_superset hle (fun k hk => Nat.mul_le_mul_left (h k) hk)
  le_iff_eq_or_succ_le := fun a b => by
    refine Quotient.inductionOn₂ a b (fun f g => ?_)
    constructor
    · intro hle
      have hun : ({k : Nat | f k = g k} ∪ {k : Nat | f k + 1 ≤ g k}) ∈ hypU :=
        Filter.mem_of_superset hle (fun k hk => by
          cases Nat.eq_or_lt_of_le hk with
          | inl heq => exact Or.inl heq
          | inr hlt => exact Or.inr hlt)
      cases Ultrafilter.union_mem_iff.mp hun with
      | inl heq => exact Or.inl (Quotient.sound heq)
      | inr hlt => exact Or.inr hlt
    · rintro (heq | hlt)
      · have h1 := (upMk_eq_iff f g).mp heq
        exact Filter.mem_of_superset h1 (fun k hk => by
          change f k ≤ g k; change f k = g k at hk; rw [hk])
      · exact Filter.mem_of_superset hlt (fun _ hk => Nat.le_of_succ_le hk)
  zero_or_succ := fun a => by
    refine Quotient.inductionOn a (fun f => ?_)
    have hun : ({k : Nat | f k = 0} ∪ {k : Nat | 0 < f k}) ∈ hypU :=
      Filter.mem_of_superset Filter.univ_mem (fun k _ => by
        change f k = 0 ∨ 0 < f k
        cases f k with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr (Nat.zero_lt_succ m))
    cases Ultrafilter.union_mem_iff.mp hun with
    | inl h0 => exact Or.inl (Quotient.sound h0)
    | inr hpos =>
      refine Or.inr ⟨upMk (fun k => f k - 1), ?_⟩
      exact Quotient.sound (Filter.mem_of_superset hpos (fun k hk => by
        change f k = f k - 1 + 1; change 0 < f k at hk; omega))

private theorem evalTerm_ultrapower {n : Nat} (f : Fin n → Nat → Nat) (t : ArithTerm n) :
    evalTerm ultrapowerModel (fun i => upMk (f i)) t =
      upMk (fun k => evalTerm natModel (fun i => f i k) t) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add a b iha ihb =>
    change upAdd (evalTerm ultrapowerModel _ a) (evalTerm ultrapowerModel _ b) = _
    rw [iha, ihb]; rfl
  | mul a b iha ihb =>
    change upMul (evalTerm ultrapowerModel _ a) (evalTerm ultrapowerModel _ b) = _
    rw [iha, ihb]; rfl

private theorem envCons_upMk_eq {k : Nat} (g : Nat → Nat) (f : Fin k → Nat → Nat) :
    (envCons (upMk g) (fun i => upMk (f i)) : Fin (k + 1) → ultrapowerModel.Carrier) =
      (fun i => upMk (envCons g f i) : Fin (k + 1) → ultrapowerModel.Carrier) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

private theorem envCons_nat_eq {k : Nat} (g : Nat → Nat) (f : Fin k → Nat → Nat) (m : Nat) :
    (fun i => envCons g f i m : Fin (k + 1) → natModel.Carrier) =
      (envCons (g m) (fun i => f i m) : Fin (k + 1) → natModel.Carrier) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

private theorem los_theorem {n : Nat} (φ : ArithFormula n) (f : Fin n → Nat → Nat) :
    evalFormula ultrapowerModel (fun i => upMk (f i)) φ ↔
      {k : Nat | evalFormula natModel (fun i => f i k) φ} ∈ hypU := by
  induction φ with
  | eq a b =>
    change evalTerm ultrapowerModel _ a = evalTerm ultrapowerModel _ b ↔ _
    rw [evalTerm_ultrapower, evalTerm_ultrapower]
    exact upMk_eq_iff _ _
  | le a b =>
    change upLe (evalTerm ultrapowerModel _ a) (evalTerm ultrapowerModel _ b) ↔ _
    rw [evalTerm_ultrapower, evalTerm_ultrapower]
    rfl
  | falsum =>
    change False ↔ (∅ : Set Nat) ∈ hypU
    exact ⟨False.elim, fun h => hypU.empty_notMem h⟩
  | imp φ ψ ih1 ih2 =>
    change (evalFormula ultrapowerModel _ φ → evalFormula ultrapowerModel _ ψ) ↔
      {k : Nat | evalFormula natModel (fun i => f i k) φ →
        evalFormula natModel (fun i => f i k) ψ} ∈ hypU
    rw [ih1, ih2]
    let A : Set Nat := {k : Nat | evalFormula natModel (fun i => f i k) φ}
    let B : Set Nat := {k : Nat | evalFormula natModel (fun i => f i k) ψ}
    change (A ∈ hypU → B ∈ hypU) ↔ {k : Nat | k ∈ A → k ∈ B} ∈ hypU
    constructor
    · intro h
      by_cases hA : A ∈ hypU
      · exact Filter.mem_of_superset (h hA) (fun _ hb _ => hb)
      · have hAc : Aᶜ ∈ hypU := Ultrafilter.compl_mem_iff_notMem.mpr hA
        exact Filter.mem_of_superset hAc (fun _ hna ha => (hna ha).elim)
    · intro hImp hA
      exact Filter.mem_of_superset (Filter.inter_mem hImp hA) (fun _ ⟨hab, ha⟩ => hab ha)
  | bex t φ ih =>
    change (∃ x : ultrapowerModel.Carrier,
        ultrapowerModel.le x (evalTerm ultrapowerModel _ t) ∧
        evalFormula ultrapowerModel (envCons x (fun i => upMk (f i))) φ) ↔
      {k : Nat | ∃ x : Nat, x ≤ evalTerm natModel (fun i => f i k) t ∧
        evalFormula natModel (envCons x (fun i => f i k)) φ} ∈ hypU
    rw [evalTerm_ultrapower]
    constructor
    · rintro ⟨x, hle, hφ⟩
      rcases Quotient.exists_rep x with ⟨g, hg⟩
      have hxg : x = upMk g := hg.symm
      rw [hxg] at hle hφ
      rw [envCons_upMk_eq g f, ih] at hφ
      have hle' : {k : Nat | g k ≤ evalTerm natModel (fun i => f i k) t} ∈ hypU := hle
      exact Filter.mem_of_superset (Filter.inter_mem hle' hφ) (fun k ⟨hk1, hk2⟩ => by
        refine ⟨g k, hk1, ?_⟩
        change evalFormula natModel (fun i => envCons g f i k) φ at hk2
        rwa [envCons_nat_eq g f k] at hk2)
    · intro hS
      let S := {k : Nat | ∃ x : Nat, x ≤ evalTerm natModel (fun i => f i k) t ∧
        evalFormula natModel (envCons x (fun i => f i k)) φ}
      let g : Nat → Nat := fun k => if h : k ∈ S then Classical.choose h else 0
      refine ⟨upMk g, ?_, ?_⟩
      · exact Filter.mem_of_superset hS (fun k hk => by
          change g k ≤ evalTerm natModel (fun i => f i k) t
          dsimp only [g]
          rw [dif_pos hk]
          exact (Classical.choose_spec hk).1)
      · rw [envCons_upMk_eq g f, ih]
        exact Filter.mem_of_superset hS (fun k hk => by
          change evalFormula natModel (fun i => envCons g f i k) φ
          rw [envCons_nat_eq g f k]
          dsimp only [g]
          rw [dif_pos hk]
          exact (Classical.choose_spec hk).2)
  | ex φ ih =>
    change (∃ x : ultrapowerModel.Carrier,
        evalFormula ultrapowerModel (envCons x (fun i => upMk (f i))) φ) ↔
      {k : Nat | ∃ x : Nat, evalFormula natModel (envCons x (fun i => f i k)) φ} ∈ hypU
    constructor
    · rintro ⟨x, hφ⟩
      rcases Quotient.exists_rep x with ⟨g, hg⟩
      have hxg : x = upMk g := hg.symm
      rw [hxg, envCons_upMk_eq g f, ih] at hφ
      exact Filter.mem_of_superset hφ (fun k hk => by
        refine ⟨g k, ?_⟩
        change evalFormula natModel (fun i => envCons g f i k) φ at hk
        rwa [envCons_nat_eq g f k] at hk)
    · intro hS
      let S := {k : Nat | ∃ x : Nat, evalFormula natModel (envCons x (fun i => f i k)) φ}
      let g : Nat → Nat := fun k => if h : k ∈ S then Classical.choose h else 0
      refine ⟨upMk g, ?_⟩
      rw [envCons_upMk_eq g f, ih]
      exact Filter.mem_of_superset hS (fun k hk => by
        change evalFormula natModel (fun i => envCons g f i k) φ
        rw [envCons_nat_eq g f k]
        dsimp only [g]
        rw [dif_pos hk]
        exact Classical.choose_spec hk)

private theorem ultrapower_std (n : Nat) : ultrapowerModel.std n = upMk (fun _ => n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change upAdd (ultrapowerModel.std n) (upMk (fun _ => 1)) = upMk (fun _ => n + 1)
    rw [ih]
    rfl

private theorem ultrapower_nonstandard : IsNonstandard ultrapowerModel := by
  refine ⟨upMk id, fun n => ?_⟩
  rw [ultrapower_std]
  have hfin : Set.Finite {k : Nat | k ≤ n} := Set.finite_le_nat n
  have hcompl : ({k : Nat | k ≤ n})ᶜ ∈ hypU := hfin.compl_mem_hyperfilter
  refine ⟨Filter.mem_of_superset hcompl (fun k hk => by
      change n ≤ k
      change ¬ k ≤ n at hk
      omega), fun heq => ?_⟩
  have hmem : {k : Nat | n = k} ∈ hypU := (upMk_eq_iff _ _).mp heq
  have hemp : (∅ : Set Nat) ∈ hypU :=
    Filter.mem_of_superset (Filter.inter_mem hcompl hmem) (fun k ⟨h1, h2⟩ => by
      change ¬ k ≤ n at h1
      change n = k at h2
      omega)
  exact hypU.empty_notMem hemp

private theorem eval_envCons_upMk {k : Nat} (φ : ArithFormula (k + 1))
    (g : Nat → Nat) (pf : Fin k → Nat → Nat) :
    evalFormula ultrapowerModel (envCons (upMk g) (fun i => upMk (pf i))) φ ↔
      {m : Nat | evalFormula natModel (envCons (g m) (fun i => pf i m)) φ} ∈ hypU := by
  rw [envCons_upMk_eq g pf, los_theorem]
  have hset : {m : Nat | evalFormula natModel (fun i => envCons g pf i m) φ} =
      {m : Nat | evalFormula natModel (envCons (g m) (fun i => pf i m)) φ} := by
    ext m
    change evalFormula natModel (fun i => envCons g pf i m) φ ↔
      evalFormula natModel (envCons (g m) (fun i => pf i m)) φ
    rw [envCons_nat_eq g pf m]
  rw [hset]

private theorem ultrapower_isigma1 : SatisfiesISigma1 ultrapowerModel := by
  intro k φ _ p h0 hstep x
  let pf : Fin k → Nat → Nat := fun i => Classical.choose (Quotient.exists_rep (p i))
  have hpf : p = fun i => upMk (pf i) := by
    funext i
    exact (Classical.choose_spec (Quotient.exists_rep (p i))).symm
  rw [hpf] at h0 hstep ⊢
  rcases Quotient.exists_rep x with ⟨fx, hfx⟩
  have hxfx : x = upMk fx := hfx.symm
  rw [hxfx]
  have h0' : {m : Nat | evalFormula natModel (envCons (0 : Nat) (fun i => pf i m)) φ} ∈ hypU :=
    (eval_envCons_upMk φ (fun _ => 0) pf).mp h0
  have hstep' : {m : Nat | ∀ y : Nat,
      evalFormula natModel (envCons y (fun i => pf i m)) φ →
      evalFormula natModel (envCons (y + 1) (fun i => pf i m)) φ} ∈ hypU := by
    by_contra hnot
    let B := {m : Nat | ∃ y : Nat,
      evalFormula natModel (envCons y (fun i => pf i m)) φ ∧
      ¬ evalFormula natModel (envCons (y + 1) (fun i => pf i m)) φ}
    have hB : B ∈ hypU := by
      have hc := Ultrafilter.compl_mem_iff_notMem.mpr hnot
      exact Filter.mem_of_superset hc (fun m hm => by
        change ¬ (∀ y : Nat, evalFormula natModel (envCons y (fun i => pf i m)) φ →
          evalFormula natModel (envCons (y + 1) (fun i => pf i m)) φ) at hm
        by_contra hno
        apply hm
        intro y hy
        by_contra hny
        exact hno ⟨y, hy, hny⟩)
    let gy : Nat → Nat := fun m => if h : m ∈ B then Classical.choose h else 0
    have hgy_true : evalFormula ultrapowerModel (envCons (upMk gy) (fun i => upMk (pf i))) φ := by
      apply (eval_envCons_upMk φ gy pf).mpr
      exact Filter.mem_of_superset hB (fun m hm => by
        change evalFormula natModel (envCons (gy m) (fun i => pf i m)) φ
        dsimp only [gy]
        rw [dif_pos hm]
        exact (Classical.choose_spec hm).1)
    have hgy_succ : {m : Nat | evalFormula natModel (envCons (gy m + 1) (fun i => pf i m)) φ} ∈ hypU :=
      (eval_envCons_upMk φ (fun m => gy m + 1) pf).mp (hstep (upMk gy) hgy_true)
    have hemp : (∅ : Set Nat) ∈ hypU :=
      Filter.mem_of_superset (Filter.inter_mem hB hgy_succ) (fun m ⟨hmB, hmS⟩ => by
        change evalFormula natModel (envCons (gy m + 1) (fun i => pf i m)) φ at hmS
        dsimp only [gy] at hmS
        rw [dif_pos hmB] at hmS
        exact (Classical.choose_spec hmB).2 hmS)
    exact hypU.empty_notMem hemp
  apply (eval_envCons_upMk φ fx pf).mpr
  exact Filter.mem_of_superset (Filter.inter_mem h0' hstep') (fun m ⟨hm0, hmS⟩ => by
    change evalFormula natModel (envCons (fx m) (fun i => pf i m)) φ
    induction fx m with
    | zero => exact hm0
    | succ y ih => exact hmS y ih)

private theorem ultrapower_truePi1 : SatisfiesTruePi1 ultrapowerModel := by
  intro θ _ hnat
  have h0 : (Fin.elim0 : Fin 0 → ultrapowerModel.Carrier) = fun i => upMk (Fin.elim0 i) := by
    funext i; exact Fin.elim0 i
  rw [h0, los_theorem]
  exact Filter.mem_of_superset Filter.univ_mem (fun k _ => by
    have h2 : (fun i : Fin 0 => (Fin.elim0 i : Nat → Nat) k) =
        (Fin.elim0 : Fin 0 → natModel.Carrier) := by
      funext i; exact Fin.elim0 i
    change evalFormula natModel (fun i => (Fin.elim0 i : Nat → Nat) k) θ.all
    rw [h2]
    exact hnat)

private def diagHaltingPredicate (M : ArithModel) : HaltingPredicate M where
  tau := .eq (.var 0) (.var 1)
  tau_bounded := .eq (.var 0) (.var 1)
  functional_in_model := fun _ _ _ h1 h2 => h1.symm.trans h2
  realizes_std := fun n => ⟨n, rfl⟩

end UltrapowerModel

end OMA.P_mo_207257

theorem OMA.solution : type_of% @OMA.S_mo_207257.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M H hC hAbs
    exact ⟨OMA.P_mo_207257.omegaDefFormula_isSigma1 H.tau_bounded,
           OMA.P_mo_207257.eval_omegaDefFormula_iff M H hC hAbs⟩
  · intro M H hC hAbs
    exact OMA.P_mo_207257.shModel_isigma1_iff_standard M H hC hAbs
  · intro M H hC hAbs hUniv
    exact (OMA.P_mo_207257.shModel_isigma1_iff_standard M H hC hAbs).trans
          (OMA.P_mo_207257.shIsStandard_iff_truePi1 M H hUniv)
  · refine ⟨OMA.P_mo_207257.ultrapowerModel,
            OMA.P_mo_207257.ultrapower_nonstandard,
            OMA.P_mo_207257.ultrapower_isigma1,
            OMA.P_mo_207257.ultrapower_truePi1,
            ?_,
            ⟨OMA.P_mo_207257.diagHaltingPredicate _⟩⟩
    intro H
    have hStd := OMA.P_mo_207257.shIsStandard_of_truePi1
      OMA.P_mo_207257.ultrapowerModel H OMA.P_mo_207257.ultrapower_truePi1
    have hC := OMA.P_mo_207257.shClosed_of_standard
      OMA.P_mo_207257.ultrapowerModel H hStd
    exact ⟨hStd, hC,
      OMA.P_mo_207257.tauAbsolute_of_standard _ H hC hStd,
      OMA.P_mo_207257.satisfiesISigma1_of_standard _ H hC hStd⟩
  · exact ⟨OMA.P_mo_207257.diagHaltingPredicate OMA.S_mo_207257.natModel⟩
