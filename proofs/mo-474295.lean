import OMAStatements.S_mo_474295
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

section ProofHelpers

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_474295
open scoped ENNReal NNReal Topology

-- 1. Surjectivity of `ratCodeToReal` and Oracle Kleene Normal Form / Optimal Machines

private lemma ratCodeToReal_surj_rat (q : ℚ) :
    ∃ c : RatCode, ratCodeToReal c = (q : ℝ) := by
  refine ⟨(intToSigned q.num, q.den - 1), ?_⟩
  have hden_pos : 0 < q.den := q.den_pos
  have hden_eq : ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) := by
    have : q.den - 1 + 1 = q.den := Nat.sub_add_cancel hden_pos
    exact_mod_cast this
  have hnum_eq : signedToReal (intToSigned q.num) = (q.num : ℝ) := by
    unfold signedToReal intToSigned
    by_cases h : q.num < 0
    · rw [if_pos h, if_pos rfl]
      have habs : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos h.le
      have : ((q.num.natAbs : ℤ) : ℝ) = ((-q.num : ℤ) : ℝ) := congrArg Int.cast habs
      simp only [Int.cast_natCast, Int.cast_neg] at this
      linarith
    · rw [if_neg h, if_neg Bool.false_ne_true]
      have hnn : 0 ≤ q.num := not_lt.1 h
      have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnn
      have : ((q.num.natAbs : ℤ) : ℝ) = (q.num : ℝ) := congrArg Int.cast habs
      simpa only [Int.cast_natCast] using this
  rw [ratCodeToReal, hden_eq, hnum_eq, Rat.cast_def]

private noncomputable def oracleBit (A : Set ℕ) (n : ℕ) : ℕ :=
  @ite ℕ (n ∈ A) (Classical.propDecidable _) 1 0

private noncomputable def oracleTbl (A : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => oracleTbl A m + oracleBit A m * 2 ^ m

private lemma oracleBit_lt_two (A : Set ℕ) (n : ℕ) : oracleBit A n < 2 := by
  unfold oracleBit; split_ifs <;> norm_num

private lemma oracleTbl_bit (A : Set ℕ) :
    ∀ m i : ℕ, i < m → oracleTbl A m / 2 ^ i % 2 = oracleBit A i := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    unfold oracleTbl
    by_cases him : i < m
    · have hdvd : 2 ^ (i + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 him
      obtain ⟨q, hq⟩ := hdvd
      have h2m : 2 ^ m = 2 ^ i * (2 * q) := by rw [hq, pow_succ]; ring
      have hpos : 0 < 2 ^ i := by positivity
      rw [h2m, show oracleBit A m * (2 ^ i * (2 * q)) = 2 ^ i * (oracleBit A m * (2 * q)) by ring,
        Nat.add_mul_div_left _ _ hpos,
        show oracleBit A m * (2 * q) = 2 * (oracleBit A m * q) by ring,
        Nat.add_mul_mod_self_left]
      exact ih i him
    · have hieq : i = m := by omega
      subst hieq
      have hlt : oracleTbl A i < 2 ^ i := by
        clear ih hi
        induction i with
        | zero => simp [oracleTbl]
        | succ k ihk =>
          unfold oracleTbl
          have hb := oracleBit_lt_two A k
          have : oracleBit A k ≤ 1 := by omega
          have : oracleBit A k * 2 ^ k ≤ 2 ^ k := by nlinarith [Nat.one_le_pow k 2 (by norm_num)]
          rw [pow_succ]; omega
      have hpos : 0 < 2 ^ i := by positivity
      rw [add_comm, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
      exact Nat.mod_eq_of_lt (oracleBit_lt_two A i)

private lemma primrec_natPair : Primrec₂ Nat.pair :=
  (Primrec.encode (α := ℕ × ℕ)).of_eq fun _ => rfl

private lemma primrec_pow : Primrec₂ (fun x y : ℕ => x ^ y) :=
  ((Primrec.nat_iff.2 Nat.Primrec.pow).comp primrec_natPair).of_eq fun p => by
    simp [Nat.unpaired, Nat.unpair_pair]

private lemma primrec_option_casesOn' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {o : α → Option β} {g : α → σ} {h : α × β → σ}
    (ho : Primrec o) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Option.casesOn (motive := fun _ => σ) (o a) (g a) (fun b => h (a, b)) :=
  Primrec.option_casesOn ho hg hh.to₂

private lemma primrec_option_bind' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α × β → Option σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).bind (fun b => g (a, b)) :=
  Primrec.option_bind hf hg.to₂

private lemma primrec_option_map' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α × β → σ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).map (fun b => g (a, b)) :=
  Primrec.option_map hf hg.to₂

private lemma primrec_list_foldr' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × β × σ → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).foldr (fun b s => h (a, b, s)) (g a) :=
  Primrec.list_foldr hf hg hh.to₂

private lemma primrec_list_rec' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {c : α → List β} {g : α → σ} {h : α × β × List β × σ → σ}
    (hc : Primrec c) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a =>
      List.recOn (motive := fun _ => σ) (c a) (g a) (fun b l ih => h (a, b, l, ih)) :=
  Primrec.list_rec hc hg hh.to₂

private lemma primrec_list_casesOn' {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {c : α → List β} {g : α → σ} {h : α × β × List β → σ}
    (hc : Primrec c) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => List.casesOn (motive := fun _ => σ) (c a) (g a) (fun b l => h (a, b, l)) :=
  Primrec.list_casesOn hc hg hh.to₂

private lemma part_mem_bind_iff' {α β : Type} {f : Part α} {g : α → Part β} {b : β} :
    b ∈ (f >>= g) ↔ ∃ a ∈ f, b ∈ g a :=
  Part.mem_bind_iff

private lemma part_mem_seq_iff' {α β : Type} {f : Part (α → β)} {x : Part α} {b : β} :
    b ∈ (f <*> x) ↔ ∃ g ∈ f, ∃ a ∈ x, g a = b := by
  change b ∈ f.bind (fun g => x.map g) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]

private lemma part_ofOption_some {α : Type*} (a : α) :
    Part.ofOption (some a) = Part.some a := by
  ext b; simp

private lemma part_ofOption_some_bind {α β : Type*} (a : α) (f : α → Part β) :
    (Part.ofOption (some a)).bind f = f a := by
  ext b; simp

private lemma part_comp_prim {f : ℕ →. ℕ} {g : ℕ → ℕ}
    (hf : Nat.Partrec f) (hg : Nat.Primrec g) : Nat.Partrec (fun n => f (g n)) :=
  (hf.comp (Nat.Partrec.of_primrec hg)).of_eq fun n => by
    ext v
    have hmem : v ∈ Part.bind (Part.some (g n)) (fun x => f x) ↔ v ∈ f (g n) := by
      rw [Part.mem_bind_iff]
      exact ⟨fun ⟨_, ha, hv⟩ => by rcases Part.mem_some_iff.1 ha with rfl; exact hv,
        fun hv => ⟨g n, Part.mem_some _, hv⟩⟩
    exact hmem

private lemma nat_rfind_dom_of_exists {p : ℕ → Bool} (hex : ∃ st, p st = true) :
    (Nat.rfind fun st => Part.some (p st)).Dom := by
  classical
  refine Part.dom_iff_mem.2 ⟨Nat.find hex, Nat.mem_rfind.2 ⟨?_, ?_⟩⟩
  · simp [Nat.find_spec hex]
  · intro m hm
    have hne : p m ≠ true := Nat.find_min hex hm
    have hfalse : p m = false := by cases h : p m <;> simp_all
    simp [hfalse]

private lemma recursiveIn_rfind_bool {A : Set ℕ} {p : ℕ → ℕ → Bool}
    (hp : Nat.RecursiveIn (oracleSet A)
      (fun q => Part.some (if p q.unpair.1 q.unpair.2 = true then 0 else 1))) :
    Nat.RecursiveIn (oracleSet A) (fun x => Nat.rfind fun st => Part.some (p x st)) := by
  refine (Nat.RecursiveIn.rfind hp).of_eq fun x => ?_
  change Nat.rfind (fun n => Part.map (fun m => (m = 0 : Bool))
      (Part.some (if p (Nat.pair x n).unpair.1 (Nat.pair x n).unpair.2 = true then 0 else 1))) =
    Nat.rfind fun st => Part.some (p x st)
  congr 1; funext n
  simp only [Nat.unpair_pair, Part.map_some]
  cases p x n <;> rfl

private lemma recursiveIn_oracleTbl (A : Set ℕ) :
    Nat.RecursiveIn (oracleSet A) (fun m => Part.some (oracleTbl A m)) := by
  have hbit : Nat.RecursiveIn (oracleSet A) (fun n => Part.some (oracleBit A n)) :=
    Nat.RecursiveIn.oracle _ rfl
  have hstep : Nat.RecursiveIn (oracleSet A)
      (fun p => Part.some
        (p.unpair.2.unpair.2 + oracleBit A p.unpair.2.unpair.1 * 2 ^ p.unpair.2.unpair.1)) := by
    have hpow : Nat.Primrec (fun k : ℕ => 2 ^ k) := by
      have : Primrec (fun k : ℕ => 2 ^ k) := primrec_pow.comp (Primrec.const 2) Primrec.id
      exact Primrec.nat_iff.1 this
    have hidx : Nat.Primrec (fun p : ℕ => p.unpair.2.unpair.1) :=
      Primrec.nat_iff.1 (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    have hacc : Nat.Primrec (fun p : ℕ => p.unpair.2.unpair.2) :=
      Primrec.nat_iff.1 (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    have hcomb : Nat.Primrec (fun q : ℕ =>
        q.unpair.1 + q.unpair.2.unpair.1 * 2 ^ q.unpair.2.unpair.2) :=
      Primrec.nat_iff.1 (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.nat_mul.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
          (primrec_pow.comp (Primrec.const 2)
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))
    have hpair1 : Nat.RecursiveIn (oracleSet A)
        (fun p => Part.some (Nat.pair (oracleBit A p.unpair.2.unpair.1) p.unpair.2.unpair.1)) := by
      have := Nat.RecursiveIn.pair (hbit.comp hidx.recursiveIn) hidx.recursiveIn
      refine this.of_eq fun p => by ext v; simp [part_mem_seq_iff', eq_comm]
    have hpair2 : Nat.RecursiveIn (oracleSet A)
        (fun p => Part.some (Nat.pair p.unpair.2.unpair.2
          (Nat.pair (oracleBit A p.unpair.2.unpair.1) p.unpair.2.unpair.1))) := by
      have := Nat.RecursiveIn.pair hacc.recursiveIn hpair1
      refine this.of_eq fun p => by ext v; simp [part_mem_seq_iff', eq_comm]
    have := hcomb.recursiveIn.comp hpair2
    refine this.of_eq fun p => by ext v; simp [Nat.unpair_pair]
  have hrec := Nat.RecursiveIn.prec Nat.RecursiveIn.zero hstep
  have harg : Nat.Primrec (fun m : ℕ => Nat.pair 0 m) :=
    Primrec.nat_iff.1 (primrec_natPair.comp (Primrec.const 0) Primrec.id)
  refine (hrec.comp harg.recursiveIn).of_eq fun m => ?_
  have h1 : ∀ k : ℕ,
      Nat.rec (motive := fun _ => Part ℕ) (0 : Part ℕ)
        (fun y IH => IH.bind fun i => Part.some (i + oracleBit A y * 2 ^ y)) k =
        Part.some (oracleTbl A k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Nat.rec (motive := fun _ => Part ℕ) (0 : Part ℕ) _ k).bind _ =
        Part.some (oracleTbl A (k + 1))
      rw [ih]
      ext v; simp [oracleTbl]
  ext v
  simp only [part_mem_bind_iff', Nat.unpair_pair]
  constructor
  · rintro ⟨p, hp, hv⟩
    have hpe : p = Nat.pair 0 m := by simpa using hp
    subst hpe
    simpa [Nat.unpair_pair, h1] using hv
  · intro hv
    refine ⟨Nat.pair 0 m, by simp, ?_⟩
    simpa [Nat.unpair_pair, h1] using hv

private def IsPrefixTbl (A : Set ℕ) (m tbl : ℕ) : Prop :=
  ∀ i < m, tbl / 2 ^ i % 2 = oracleBit A i

private lemma isPrefixTbl_oracleTbl (A : Set ℕ) (m : ℕ) :
    IsPrefixTbl A m (oracleTbl A m) :=
  oracleTbl_bit A m

private lemma recursiveIn_normal_form (A : Set ℕ) {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn (oracleSet A) f) :
    ∃ F : ℕ →. ℕ, Nat.Partrec F ∧
      (∀ m tbl n v, IsPrefixTbl A m tbl → v ∈ F (Nat.pair (Nat.pair m tbl) n) → v ∈ f n) ∧
      (∀ m m' tbl tbl' n v, m ≤ m' → IsPrefixTbl A m tbl → IsPrefixTbl A m' tbl' →
        v ∈ F (Nat.pair (Nat.pair m tbl) n) → v ∈ F (Nat.pair (Nat.pair m' tbl') n)) ∧
      (∀ n v, v ∈ f n → ∃ m, v ∈ F (Nat.pair (Nat.pair m (oracleTbl A m)) n)) := by
  induction hf with
  | zero =>
    refine ⟨fun _ => Part.some 0, Nat.Partrec.zero, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ hv; exact hv
    · intro _ _ _ _ _ _ _ _ _ hv; exact hv
    · intro _ _ hv; exact ⟨0, hv⟩
  | succ =>
    refine ⟨fun p => Part.some (p.unpair.2 + 1),
      Nat.Partrec.of_primrec (Primrec.nat_iff.1
        (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))), ?_, ?_, ?_⟩
    · intro _ _ n v _ hv; simpa [Nat.unpair_pair] using hv
    · intro _ _ _ _ n v _ _ _ hv; simpa [Nat.unpair_pair] using hv
    · intro n v hv; exact ⟨0, by simpa [Nat.unpair_pair] using hv⟩
  | left =>
    refine ⟨fun p => Part.some p.unpair.2.unpair.1,
      Nat.Partrec.of_primrec (Primrec.nat_iff.1
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))), ?_, ?_, ?_⟩
    · intro _ _ n v _ hv; simpa [Nat.unpair_pair] using hv
    · intro _ _ _ _ n v _ _ _ hv; simpa [Nat.unpair_pair] using hv
    · intro n v hv; exact ⟨0, by simpa [Nat.unpair_pair] using hv⟩
  | right =>
    refine ⟨fun p => Part.some p.unpair.2.unpair.2,
      Nat.Partrec.of_primrec (Primrec.nat_iff.1
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))), ?_, ?_, ?_⟩
    · intro _ _ n v _ hv; simpa [Nat.unpair_pair] using hv
    · intro _ _ _ _ n v _ _ _ hv; simpa [Nat.unpair_pair] using hv
    · intro n v hv; exact ⟨0, by simpa [Nat.unpair_pair] using hv⟩
  | oracle g hg =>
    have hgeq : g = fun n => Part.some (oracleBit A n) := by
      exact Set.mem_singleton_iff.1 hg
    subst hgeq
    let F : ℕ →. ℕ := fun p =>
      let m := p.unpair.1.unpair.1
      let tbl := p.unpair.1.unpair.2
      let n := p.unpair.2
      Part.assert (n < m) fun _ => Part.some (tbl / 2 ^ n % 2)
    have hF : Nat.Partrec F := by
      have hcond : Primrec (fun p : ℕ =>
          if p.unpair.2 < p.unpair.1.unpair.1 then
            some (p.unpair.1.unpair.2 / 2 ^ p.unpair.2 % 2)
          else none) := by
        have hm : Primrec (fun p : ℕ => p.unpair.1.unpair.1) :=
          Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
        have ht : Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
          Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
        have hn : Primrec (fun p : ℕ => p.unpair.2) :=
          Primrec.snd.comp Primrec.unpair
        have hlt : PrimrecPred (fun p : ℕ => p.unpair.2 < p.unpair.1.unpair.1) :=
          Primrec.nat_lt.comp hn hm
        have hval : Primrec (fun p : ℕ => p.unpair.1.unpair.2 / 2 ^ p.unpair.2 % 2) :=
          Primrec.nat_mod.comp
            (Primrec.nat_div.comp ht (primrec_pow.comp (Primrec.const 2) hn))
            (Primrec.const 2)
        exact Primrec.ite hlt (Primrec.option_some.comp hval) (Primrec.const none)
      have hp : Partrec (fun p : ℕ =>
          Part.ofOption (if p.unpair.2 < p.unpair.1.unpair.1 then
            some (p.unpair.1.unpair.2 / 2 ^ p.unpair.2 % 2)
          else none : Option ℕ)) :=
        Computable.ofOption hcond.to_comp
      refine (Partrec.nat_iff.1 hp).of_eq fun p => ?_
      dsimp only [F]
      by_cases h : p.unpair.2 < p.unpair.1.unpair.1
      · ext v; simp [h]
      · ext v; simp [h]
    refine ⟨F, hF, ?_, ?_, ?_⟩
    · intro m tbl n v hpre hv
      simp only [F, Nat.unpair_pair, Part.mem_assert_iff, Part.mem_some_iff] at hv
      obtain ⟨hnm, rfl⟩ := hv
      simp [hpre n hnm]
    · intro m m' tbl tbl' n v hmm' hpre hpre' hv
      simp only [F, Nat.unpair_pair, Part.mem_assert_iff, Part.mem_some_iff] at hv ⊢
      obtain ⟨hnm, rfl⟩ := hv
      exact ⟨lt_of_lt_of_le hnm hmm', by rw [hpre n hnm, hpre' n (lt_of_lt_of_le hnm hmm')]⟩
    · intro n v hv
      simp only [Part.mem_some_iff] at hv
      refine ⟨n + 1, ?_⟩
      simp only [F, Nat.unpair_pair, Part.mem_assert_iff, Part.mem_some_iff]
      exact ⟨Nat.lt_succ_self n, by rw [oracleTbl_bit A (n + 1) n (Nat.lt_succ_self n), hv]⟩
  | pair _ _ ihf ihg =>
    obtain ⟨F₁, hF₁, hs₁, hm₁, hc₁⟩ := ihf
    obtain ⟨F₂, hF₂, hs₂, hm₂, hc₂⟩ := ihg
    have hmem_p : ∀ {p q : Part ℕ} {v : ℕ},
        v ∈ (Nat.pair <$> p <*> q) ↔ ∃ a ∈ p, ∃ b ∈ q, Nat.pair a b = v := by
      intro p q v
      rw [part_mem_seq_iff']
      constructor
      · rintro ⟨g, hg, b, hb, rfl⟩
        rcases (Part.mem_map_iff _).1 hg with ⟨a, ha, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨Nat.pair a, (Part.mem_map_iff _).2 ⟨a, ha, rfl⟩, b, hb, rfl⟩
    refine ⟨fun p => Nat.pair <$> F₁ p <*> F₂ p, hF₁.pair hF₂, ?_, ?_, ?_⟩
    · intro m tbl n v hpre hv
      rcases hmem_p.1 hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      exact hmem_p.2 ⟨v₁, hs₁ m tbl n v₁ hpre hv₁, v₂, hs₂ m tbl n v₂ hpre hv₂, rfl⟩
    · intro m m' tbl tbl' n v hmm' hpre hpre' hv
      rcases hmem_p.1 hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      exact hmem_p.2 ⟨v₁, hm₁ m m' tbl tbl' n v₁ hmm' hpre hpre' hv₁,
        v₂, hm₂ m m' tbl tbl' n v₂ hmm' hpre hpre' hv₂, rfl⟩
    · intro n v hv
      rcases hmem_p.1 hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      obtain ⟨m₁, h1⟩ := hc₁ n v₁ hv₁
      obtain ⟨m₂, h2⟩ := hc₂ n v₂ hv₂
      exact ⟨max m₁ m₂, hmem_p.2 ⟨v₁, hm₁ _ _ _ _ _ _ (le_max_left _ _)
        (isPrefixTbl_oracleTbl A m₁) (isPrefixTbl_oracleTbl A _) h1,
        v₂, hm₂ _ _ _ _ _ _ (le_max_right _ _) (isPrefixTbl_oracleTbl A m₂)
        (isPrefixTbl_oracleTbl A _) h2, rfl⟩⟩
  | comp _ _ ihf ihg =>
    obtain ⟨F₁, hF₁, hs₁, hm₁, hc₁⟩ := ihf
    obtain ⟨F₂, hF₂, hs₂, hm₂, hc₂⟩ := ihg
    let F : ℕ →. ℕ := fun p => F₂ p >>= fun y => F₁ (Nat.pair p.unpair.1 y)
    have hF : Nat.Partrec F := by
      have hp : Nat.Partrec (fun p => Nat.pair <$> Part.some p.unpair.1 <*> F₂ p) :=
        Nat.Partrec.pair Nat.Partrec.left hF₂
      refine (hF₁.comp hp).of_eq fun p => ?_
      ext v
      dsimp only [F]
      constructor
      · intro h
        rcases Part.mem_bind_iff.1 h with ⟨w, hw, hv⟩
        rcases part_mem_seq_iff'.1 hw with ⟨g, hg, y, hy, rfl⟩
        rcases (Part.mem_map_iff Nat.pair).1 hg with ⟨u, hu, rfl⟩
        have hue : u = p.unpair.1 := Part.mem_some_iff.1 hu
        subst hue
        exact Part.mem_bind_iff.2 ⟨y, hy, hv⟩
      · intro h
        rcases Part.mem_bind_iff.1 h with ⟨y, hy, hv⟩
        refine Part.mem_bind_iff.2 ⟨Nat.pair p.unpair.1 y, ?_, hv⟩
        exact part_mem_seq_iff'.2
          ⟨Nat.pair p.unpair.1, (Part.mem_map_iff Nat.pair).2 ⟨p.unpair.1, Part.mem_some _, rfl⟩,
            y, hy, rfl⟩
    refine ⟨F, hF, ?_, ?_, ?_⟩
    · intro m tbl n v hpre hv
      rcases part_mem_bind_iff'.1 hv with ⟨y, hy, hv⟩
      rw [Nat.unpair_pair] at hv
      exact part_mem_bind_iff'.2 ⟨y, hs₂ m tbl n y hpre hy, hs₁ m tbl y v hpre hv⟩
    · intro m m' tbl tbl' n v hmm' hpre hpre' hv
      rcases part_mem_bind_iff'.1 hv with ⟨y, hy, hv⟩
      rw [Nat.unpair_pair] at hv
      refine part_mem_bind_iff'.2 ⟨y, hm₂ m m' tbl tbl' n y hmm' hpre hpre' hy, ?_⟩
      rw [Nat.unpair_pair]; exact hm₁ m m' tbl tbl' y v hmm' hpre hpre' hv
    · intro n v hv
      rcases part_mem_bind_iff'.1 hv with ⟨y, hy, hv⟩
      obtain ⟨m₂, h2⟩ := hc₂ n y hy
      obtain ⟨m₁, h1⟩ := hc₁ y v hv
      refine ⟨max m₁ m₂, part_mem_bind_iff'.2 ⟨y, hm₂ _ _ _ _ _ _ (le_max_right _ _)
        (isPrefixTbl_oracleTbl A m₂) (isPrefixTbl_oracleTbl A _) h2, ?_⟩⟩
      rw [Nat.unpair_pair]
      exact hm₁ _ _ _ _ _ _ (le_max_left _ _) (isPrefixTbl_oracleTbl A m₁)
        (isPrefixTbl_oracleTbl A _) h1
  | prec _ _ ihf ihg =>
    obtain ⟨F₁, hF₁, hs₁, hm₁, hc₁⟩ := ihf
    obtain ⟨F₂, hF₂, hs₂, hm₂, hc₂⟩ := ihg
    let Fstep : ℕ →. ℕ := fun q =>
      F₂ (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2))
    have hp1 : Nat.Primrec (fun q : ℕ =>
        Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2)) :=
      Primrec.nat_iff.1 (primrec_natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
        (primrec_natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.snd.comp Primrec.unpair)))
    have hFstep : Nat.Partrec Fstep := part_comp_prim hF₂ hp1
    let Fraw : ℕ →. ℕ := fun p =>
      let (an, r) := Nat.unpair p
      Nat.rec (motive := fun _ => Part ℕ) (F₁ an)
        (fun y IH => IH >>= fun i => Fstep (Nat.pair an (Nat.pair y i))) r
    have hFraw : Nat.Partrec Fraw := hF₁.prec hFstep
    let F : ℕ →. ℕ := fun p =>
      Fraw (Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2)
    have hp2 : Nat.Primrec (fun p : ℕ =>
        Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2) :=
      Primrec.nat_iff.1 (primrec_natPair.comp
        (primrec_natPair.comp
          (Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    have hF : Nat.Partrec F := part_comp_prim hFraw hp2
    have hF_zero : ∀ mt a, F (Nat.pair mt (Nat.pair a 0)) = F₁ (Nat.pair mt a) := by
      intro mt a; simp [F, Fraw, Nat.unpair_pair]
    have hF_succ : ∀ mt a r, F (Nat.pair mt (Nat.pair a (r + 1))) =
        F (Nat.pair mt (Nat.pair a r)) >>= fun i =>
          F₂ (Nat.pair mt (Nat.pair a (Nat.pair r i))) := by
      intro mt a r; simp [F, Fraw, Fstep, Nat.unpair_pair]
    refine ⟨F, hF, ?_, ?_, ?_⟩
    · intro m tbl n v hpre
      rcases Nat.pair_unpair n with hn
      rw [← hn]
      set a := n.unpair.1
      set r := n.unpair.2
      clear hn
      induction r generalizing v with
      | zero =>
        rw [hF_zero]; intro hv
        simpa [Nat.unpair_pair] using hs₁ m tbl a v hpre hv
      | succ k ihk =>
        rw [hF_succ]; intro hv
        simp only [part_mem_bind_iff'] at hv
        rcases hv with ⟨i, hi, hv⟩
        have hi' := ihk i hi
        have hv' := hs₂ m tbl (Nat.pair a (Nat.pair k i)) v hpre hv
        simp only [Nat.unpair_pair, part_mem_bind_iff'] at hi' ⊢
        exact ⟨i, hi', hv'⟩
    · intro m m' tbl tbl' n v hmm' hpre hpre'
      rw [← Nat.pair_unpair n]
      set a := n.unpair.1
      set r := n.unpair.2
      induction r generalizing v with
      | zero =>
        rw [hF_zero, hF_zero]
        exact hm₁ m m' tbl tbl' a v hmm' hpre hpre'
      | succ k ihk =>
        rw [hF_succ, hF_succ]
        intro hv
        simp only [part_mem_bind_iff'] at hv ⊢
        rcases hv with ⟨i, hi, hv⟩
        exact ⟨i, ihk i hi, hm₂ m m' tbl tbl' _ v hmm' hpre hpre' hv⟩
    · have hmF : ∀ m m' tbl tbl' a k i, m ≤ m' → IsPrefixTbl A m tbl → IsPrefixTbl A m' tbl' →
          i ∈ F (Nat.pair (Nat.pair m tbl) (Nat.pair a k)) →
          i ∈ F (Nat.pair (Nat.pair m' tbl') (Nat.pair a k)) := by
        intro m m' tbl tbl' a k i hmm' hpre hpre'
        induction k generalizing i with
        | zero =>
          rw [hF_zero, hF_zero]
          exact hm₁ m m' tbl tbl' a i hmm' hpre hpre'
        | succ j ihj =>
          rw [hF_succ, hF_succ]
          intro hi
          rcases Part.mem_bind_iff.1 hi with ⟨u, hu, hi'⟩
          exact Part.mem_bind_iff.2 ⟨u, ihj u hu, hm₂ m m' tbl tbl' _ i hmm' hpre hpre' hi'⟩
      intro n v
      rw [← Nat.pair_unpair n]
      set a := n.unpair.1
      set r := n.unpair.2
      induction r generalizing v with
      | zero =>
        intro hv
        simp only [Nat.unpair_pair] at hv
        obtain ⟨m, hm⟩ := hc₁ a v hv
        exact ⟨m, by rwa [hF_zero]⟩
      | succ k ihk =>
        intro hv
        simp only [Nat.unpair_pair, part_mem_bind_iff'] at hv
        rcases hv with ⟨i, hi, hv⟩
        obtain ⟨m₁, h1⟩ := ihk i (by simpa [Nat.unpair_pair] using hi)
        obtain ⟨m₂, h2⟩ := hc₂ (Nat.pair a (Nat.pair k i)) v hv
        refine ⟨max m₁ m₂, ?_⟩
        rw [hF_succ]
        exact Part.mem_bind_iff.2 ⟨i,
          hmF m₁ (max m₁ m₂) (oracleTbl A m₁) (oracleTbl A (max m₁ m₂)) a k i
            (le_max_left _ _) (isPrefixTbl_oracleTbl A m₁) (isPrefixTbl_oracleTbl A _) h1,
          hm₂ _ _ _ _ _ _ (le_max_right _ _) (isPrefixTbl_oracleTbl A m₂)
            (isPrefixTbl_oracleTbl A _) h2⟩
  | rfind _ ihf =>
    obtain ⟨F₁, hF₁, hs₁, hm₁, hc₁⟩ := ihf
    let G : ℕ →. ℕ := fun q =>
      F₁ (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2))
    have hpG : Nat.Primrec (fun q : ℕ =>
        Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2)) :=
      Primrec.nat_iff.1 (primrec_natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
        (primrec_natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.snd.comp Primrec.unpair)))
    have hG : Nat.Partrec G := part_comp_prim hF₁ hpG
    let isZ : ℕ → Bool := fun w => w == 0
    have hisZ : ∀ w : ℕ, (w == 0) = (w = 0 : Bool) := by
      intro w; cases w <;> rfl
    let F : ℕ →. ℕ := fun p =>
      Nat.rfind fun y => Part.map isZ (G (Nat.pair p y))
    have hF : Nat.Partrec F := by
      refine hG.rfind.of_eq fun p => ?_
      change Nat.rfind (fun n => Part.map (fun m => (m = 0 : Bool)) (G (Nat.pair p n))) = F p
      dsimp only [F, isZ]
      have _ := hisZ
      congr 1
    refine ⟨F, hF, ?_, ?_, ?_⟩
    · intro m tbl a y hpre hy
      rcases Nat.mem_rfind.1 hy with ⟨hy1, hy2⟩
      refine Nat.mem_rfind.2 ⟨?_, ?_⟩
      · rcases (Part.mem_map_iff _).1 hy1 with ⟨w, hw, hw0⟩
        simp only [G, Nat.unpair_pair] at hw
        have hwz : w = 0 := by simpa [isZ] using hw0
        subst hwz
        exact (Part.mem_map_iff _).2 ⟨0, hs₁ m tbl (Nat.pair a y) 0 hpre hw, by simp⟩
      · intro k hky
        rcases (Part.mem_map_iff _).1 (hy2 hky) with ⟨w, hw, hwf⟩
        simp only [G, Nat.unpair_pair] at hw
        have hwne : w ≠ 0 := by simpa [isZ] using hwf
        exact (Part.mem_map_iff _).2 ⟨w, hs₁ m tbl (Nat.pair a k) w hpre hw, by simp [hwne]⟩
    · intro m m' tbl tbl' a y hmm' hpre hpre' hy
      rcases Nat.mem_rfind.1 hy with ⟨hy1, hy2⟩
      refine Nat.mem_rfind.2 ⟨?_, ?_⟩
      · rcases (Part.mem_map_iff _).1 hy1 with ⟨w, hw, hw0⟩
        simp only [G, Nat.unpair_pair] at hw
        refine (Part.mem_map_iff _).2 ⟨w, ?_, hw0⟩
        simp only [G, Nat.unpair_pair]
        exact hm₁ m m' tbl tbl' _ w hmm' hpre hpre' hw
      · intro k hky
        rcases (Part.mem_map_iff _).1 (hy2 hky) with ⟨w, hw, hwf⟩
        simp only [G, Nat.unpair_pair] at hw
        refine (Part.mem_map_iff _).2 ⟨w, ?_, hwf⟩
        simp only [G, Nat.unpair_pair]
        exact hm₁ m m' tbl tbl' _ w hmm' hpre hpre' hw
    · intro a y hy
      rcases Nat.mem_rfind.1 hy with ⟨hy1, hy2⟩
      have hall : ∀ k ≤ y, ∃ mk wk,
          wk ∈ F₁ (Nat.pair (Nat.pair mk (oracleTbl A mk)) (Nat.pair a k)) ∧
          (k = y → wk = 0) ∧ (k < y → wk ≠ 0) := by
        intro k hky
        by_cases h : k = y
        · subst h
          rcases (Part.mem_map_iff _).1 hy1 with ⟨w, hw, hw0⟩
          have hw0' : w = 0 := by simpa using hw0
          obtain ⟨m, hm⟩ := hc₁ (Nat.pair a k) w hw
          exact ⟨m, w, hm, fun _ => hw0', fun hlt => (lt_irrefl _ hlt).elim⟩
        · have hlt : k < y := lt_of_le_of_ne hky h
          rcases (Part.mem_map_iff _).1 (hy2 hlt) with ⟨w, hw, hwne⟩
          have hwne' : w ≠ 0 := by simpa using hwne
          obtain ⟨m, hm⟩ := hc₁ (Nat.pair a k) w hw
          exact ⟨m, w, hm, fun he => (h he).elim, fun _ => hwne'⟩
      have hexM : ∀ N : ℕ, N ≤ y →
          ∃ M : ℕ, ∀ k ≤ N, ∃ wk,
            wk ∈ F₁ (Nat.pair (Nat.pair M (oracleTbl A M)) (Nat.pair a k)) ∧
            (k = y → wk = 0) ∧ (k < y → wk ≠ 0) := by
        intro N
        induction N with
        | zero =>
          intro h0
          obtain ⟨m, w, hm, h1, h2⟩ := hall 0 h0
          exact ⟨m, fun k hk => by
            have hk0 : k = 0 := Nat.le_zero.1 hk
            subst hk0; exact ⟨w, hm, h1, h2⟩⟩
        | succ j ihj =>
          intro hjy
          obtain ⟨M₁, hM₁⟩ := ihj (Nat.le_of_succ_le hjy)
          obtain ⟨m₂, w₂, hm₂, h1, h2⟩ := hall (j + 1) hjy
          refine ⟨max M₁ m₂, fun k hk => ?_⟩
          by_cases hkj : k ≤ j
          · obtain ⟨w, hw, ha, hb⟩ := hM₁ k hkj
            exact ⟨w, hm₁ _ _ _ _ _ _ (le_max_left _ _) (isPrefixTbl_oracleTbl A M₁)
              (isPrefixTbl_oracleTbl A _) hw, ha, hb⟩
          · have hkeq : k = j + 1 := by omega
            subst hkeq
            exact ⟨w₂, hm₁ _ _ _ _ _ _ (le_max_right _ _) (isPrefixTbl_oracleTbl A m₂)
              (isPrefixTbl_oracleTbl A _) hm₂, h1, h2⟩
      obtain ⟨M, hM⟩ := hexM y le_rfl
      refine ⟨M, ?_⟩
      refine Nat.mem_rfind.2 ⟨?_, ?_⟩
      · obtain ⟨w, hw, hw0, _⟩ := hM y le_rfl
        exact (Part.mem_map_iff _).2
          ⟨w, by simpa [G, Nat.unpair_pair] using hw, by simp [isZ, hw0 rfl]⟩
      · intro k hky
        obtain ⟨w, hw, _, hwne⟩ := hM k hky.le
        exact (Part.mem_map_iff _).2
          ⟨w, by simpa [G, Nat.unpair_pair] using hw, by simp [isZ, hwne hky]⟩

private noncomputable def uEvaln (A : Set ℕ) (k c n : ℕ) : Option ℕ :=
  (Nat.Partrec.Code.ofNatCode c).evaln k.unpair.1
    (Nat.pair (Nat.pair k.unpair.2 (oracleTbl A k.unpair.2)) n)

private lemma primrec_uEvaln_raw :
    Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      (Nat.Partrec.Code.ofNatCode q.2.1).evaln q.1.1.unpair.1
        (Nat.pair (Nat.pair q.1.1.unpair.2 q.1.2) q.2.2) := by
  have hc : Primrec (fun n : ℕ => Nat.Partrec.Code.ofNatCode n) := by
    rw [show Nat.Partrec.Code.ofNatCode = Denumerable.ofNat Nat.Partrec.Code from
      Nat.Partrec.Code.ofNatCode_eq.symm]
    exact Primrec.ofNat Nat.Partrec.Code
  exact Nat.Partrec.Code.primrec_evaln.comp
    (Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
        (hc.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_natPair.comp
        (primrec_natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))

private lemma recursiveIn_exists_uEvaln (A : Set ℕ) {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn (oracleSet A) f) :
    ∃ c : ℕ,
      (∀ k n v, uEvaln A k c n = some v → v ∈ f n) ∧
      (∀ n v, v ∈ f n → ∃ k, uEvaln A k c n = some v) := by
  obtain ⟨F, hF, hsound, _, hcomp⟩ := recursiveIn_normal_form A hf
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.1 hF
  refine ⟨code.encodeCode, ?_, ?_⟩
  · intro k n v hv
    unfold uEvaln at hv
    rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq,
      Denumerable.ofNat_encode] at hv
    have hvF : v ∈ F (Nat.pair (Nat.pair k.unpair.2 (oracleTbl A k.unpair.2)) n) := by
      rw [← hcode]; exact Nat.Partrec.Code.evaln_sound hv
    exact hsound k.unpair.2 (oracleTbl A k.unpair.2) n v
      (isPrefixTbl_oracleTbl A _) hvF
  · intro n v hv
    obtain ⟨m, hm⟩ := hcomp n v hv
    rw [← hcode] at hm
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hm
    refine ⟨Nat.pair s m, ?_⟩
    unfold uEvaln
    rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq,
      Denumerable.ofNat_encode, Nat.unpair_pair]
    exact hs

-- Unary self-delimiting prefix coding over `Fin a` (`a ≥ 2`)

private def zeroDig {a : ℕ} (ha : 2 ≤ a) : Fin a := ⟨0, by omega⟩
private def oneDig {a : ℕ} (ha : 2 ≤ a) : Fin a := ⟨1, by omega⟩

private lemma zeroDig_ne_oneDig {a : ℕ} (ha : 2 ≤ a) : zeroDig ha ≠ oneDig ha := by
  intro h; have := congrArg Fin.val h; simp [zeroDig, oneDig] at this

private def unaryCode {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : List (Fin a) :=
  List.replicate n (oneDig ha) ++ [zeroDig ha]

private def splitUnary {a : ℕ} (ha : 2 ≤ a) : List (Fin a) → Option (ℕ × List (Fin a))
  | [] => none
  | d :: rest =>
    if d.1 = 0 then some (0, rest)
    else if d.1 = 1 then
      match splitUnary ha rest with
      | none => none
      | some (n, tl) => some (n + 1, tl)
    else none

private lemma splitUnary_append {a : ℕ} (ha : 2 ≤ a) (n : ℕ) (tl : List (Fin a)) :
    splitUnary ha (unaryCode ha n ++ tl) = some (n, tl) := by
  induction n with
  | zero => simp [unaryCode, splitUnary, zeroDig]
  | succ k ih =>
    have : unaryCode ha (k + 1) ++ tl = oneDig ha :: (unaryCode ha k ++ tl) := by
      simp [unaryCode, List.replicate_succ]
    rw [this, splitUnary]
    simp only [oneDig, Nat.one_ne_zero, ↓reduceIte, ih]

private lemma splitUnary_prefix_unique {a : ℕ} (ha : 2 ≤ a) {p q : List (Fin a)}
    {n₁ n₂ : ℕ} {t₁ t₂ : List (Fin a)}
    (h1 : splitUnary ha p = some (n₁, t₁)) (h2 : splitUnary ha q = some (n₂, t₂))
    (hpq : p <+: q) : n₁ = n₂ ∧ t₁ <+: t₂ := by
  induction p generalizing q n₁ n₂ with
  | nil => simp [splitUnary] at h1
  | cons d rest ih =>
    rcases hpq with ⟨s, hs⟩
    rw [List.cons_append] at hs
    subst hs
    simp only [splitUnary] at h1 h2
    by_cases h0 : d.1 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 h2
      exact ⟨h1.1.symm.trans h2.1, h1.2 ▸ h2.2 ▸ ⟨s, rfl⟩⟩
    · by_cases h1d : d.1 = 1
      · simp only [h1d, ↓reduceIte] at h1 h2
        cases hr1 : splitUnary ha rest with
        | none => simp [hr1] at h1
        | some r1 =>
          rcases r1 with ⟨m1, l1⟩
          cases hr2 : splitUnary ha (rest ++ s) with
          | none => simp [hr2] at h2
          | some r2 =>
            rcases r2 with ⟨m2, l2⟩
            rw [hr1] at h1; rw [hr2] at h2
            injection h1 with h1'; injection h2 with h2'
            injection h1' with hm1 hl1; injection h2' with hm2 hl2
            subst hm1; subst hl1; subst hm2; subst hl2
            obtain ⟨he, ht⟩ := ih hr1 hr2 ⟨s, rfl⟩
            exact ⟨by omega, ht⟩
      · simp [h0, h1d] at h1

private lemma primrec_splitUnary {a : ℕ} (ha : 2 ≤ a) :
    Primrec (splitUnary ha) := by
  have hd : Primrec (fun p : List (Fin a) × (Fin a × List (Fin a) × Option (ℕ × List (Fin a))) =>
      p.2.1.1) :=
    Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)
  have hrest : Primrec (fun p : List (Fin a) × (Fin a × List (Fin a) × Option (ℕ × List (Fin a))) =>
      p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hih : Primrec (fun p : List (Fin a) × (Fin a × List (Fin a) × Option (ℕ × List (Fin a))) =>
      p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 : PrimrecPred (fun p : List (Fin a) ×
      (Fin a × List (Fin a) × Option (ℕ × List (Fin a))) =>
      p.2.1.1 = 0) :=
    Primrec.eq.comp hd (Primrec.const 0)
  have h1 : PrimrecPred (fun p : List (Fin a) ×
      (Fin a × List (Fin a) × Option (ℕ × List (Fin a))) =>
      p.2.1.1 = 1) :=
    Primrec.eq.comp hd (Primrec.const 1)
  have hbr1 := primrec_option_casesOn' hih
    (Primrec.const (none : Option (ℕ × List (Fin a))))
    (Primrec.option_some.comp (Primrec.pair
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))
  have hstep := Primrec.ite h0
    (Primrec.option_some.comp (Primrec.pair (Primrec.const 0) hrest))
    (Primrec.ite h1 hbr1 (Primrec.const (none : Option (ℕ × List (Fin a)))))
  refine (primrec_list_rec' (β := Fin a) Primrec.id
    (Primrec.const (none : Option (ℕ × List (Fin a)))) hstep).of_eq fun l => ?_
  have hrec : ∀ m : List (Fin a),
      List.recOn (motive := fun _ => Option (ℕ × List (Fin a))) m none
        (fun b l' r => if b.1 = 0 then some (0, l')
          else if b.1 = 1 then
            Option.casesOn (motive := fun _ => Option (ℕ × List (Fin a))) r none
              (fun x => some (x.1 + 1, x.2))
          else none) = splitUnary ha m := by
    intro m
    induction m with
    | nil => rfl
    | cons c cs ih =>
      unfold splitUnary
      change (if c.1 = 0 then some (0, cs)
        else if c.1 = 1 then
          Option.casesOn (motive := fun _ => Option (ℕ × List (Fin a)))
            (List.recOn (motive := fun _ => Option (ℕ × List (Fin a))) cs none
              (fun b l' r => if b.1 = 0 then some (0, l')
                else if b.1 = 1 then
                  Option.casesOn (motive := fun _ => Option (ℕ × List (Fin a))) r none
                    (fun x => some (x.1 + 1, x.2))
                else none))
            none (fun x => some (x.1 + 1, x.2))
        else none) = _
      rw [ih]
      by_cases hc0 : c.1 = 0
      · rw [if_pos hc0, if_pos hc0]
      · rw [if_neg hc0, if_neg hc0]
        by_cases hc1 : c.1 = 1
        · rw [if_pos hc1, if_pos hc1]
          cases splitUnary ha cs <;> rfl
        · rw [if_neg hc1, if_neg hc1]
  exact hrec l

-- Helper to lift `List.IsPrefix` decidability in a `Primrec` way
private def listEqBool {a : ℕ} : List (Fin a) → List (Fin a) → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x.1 == y.1) && listEqBool xs ys
  | _, _ => false

private lemma listEqBool_eq_true {a : ℕ} (p q : List (Fin a)) :
    listEqBool p q = true ↔ p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [listEqBool]
  | cons x xs ih =>
    cases q with
    | nil => simp [listEqBool]
    | cons y ys =>
      simp only [listEqBool, Bool.and_eq_true, beq_iff_eq, ih, List.cons.injEq, Fin.ext_iff]

private def isPrefixBool {a : ℕ} (p q : List (Fin a)) : Bool :=
  Nat.ble p.length q.length && listEqBool p (q.take p.length)

private lemma isPrefixBool_eq_true {a : ℕ} (p q : List (Fin a)) :
    isPrefixBool p q = true ↔ p <+: q := by
  unfold isPrefixBool
  rw [Bool.and_eq_true, Nat.ble_eq, listEqBool_eq_true]
  constructor
  · rintro ⟨_, hp⟩
    refine ⟨q.drop p.length, ?_⟩
    have := List.take_append_drop p.length q
    rwa [← hp] at this
  · rintro ⟨s, rfl⟩
    exact ⟨by simp, by simp⟩

-- Clean `Primrec` lifting lemma for `RecursiveIn`
private lemma nat_recursiveIn_of_primrec_pair {A : Set ℕ} {g : ℕ → ℕ}
    (hg : Nat.RecursiveIn (oracleSet A) (fun n => Part.some (g n)))
    {h : ℕ → ℕ → ℕ} (hh : Primrec₂ h) :
    Nat.RecursiveIn (oracleSet A) (fun n => Part.some (h n (g n))) := by
  have hp := Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hg
  have hc : Nat.Primrec (fun q : ℕ => h q.unpair.1 q.unpair.2) :=
    Primrec.nat_iff.1 (hh.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))
  refine (hc.recursiveIn.comp hp).of_eq fun n => by
    ext v; simp [part_mem_seq_iff', Nat.unpair_pair]

private lemma primrec_fromDigits (a : ℕ) :
    Primrec (fun ds : List (Fin a) => ds.foldr (fun (d : Fin a) acc => d.1 + a * acc) 0) :=
  primrec_list_foldr' Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const a) (Primrec.snd.comp Primrec.snd)))

-- Universal plain & prefix-free oracle machine constructors

private noncomputable def haltedBy (A : Set ℕ) (st c e : ℕ) : Option ℕ :=
  (List.range (st + 1)).findSome? (fun k => uEvaln A k c e)

private lemma haltedBy_eq_some_iff {A : Set ℕ} {st c e v : ℕ} :
    haltedBy A st c e = some v → ∃ k ≤ st, uEvaln A k c e = some v := by
  unfold haltedBy
  intro h
  obtain ⟨k, hk, hv⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨k, Nat.lt_succ_iff.1 (List.mem_range.1 hk), hv⟩

private lemma haltedBy_isSome_of_le {A : Set ℕ} {k st c e v : ℕ} (hks : k ≤ st)
    (hv : uEvaln A k c e = some v) : (haltedBy A st c e).isSome = true := by
  unfold haltedBy
  cases hf : (List.range (st + 1)).findSome? (fun k => uEvaln A k c e) with
  | some w => rfl
  | none =>
    have := List.findSome?_eq_none_iff.1 hf k (List.mem_range.2 (Nat.lt_succ_of_le hks))
    rw [hv] at this; cases this

private lemma haltedBy_raw_primrec :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (List.range (q.1.1.1 + 1)).findSome? (fun k =>
        (Nat.Partrec.Code.ofNatCode q.1.2).evaln k.unpair.1
          (Nat.pair (Nat.pair k.unpair.2 (q.1.1.2 / 2 ^ 0 % (2 ^ k.unpair.2))) q.2))) := by
  -- Use `oracleTbl A (st + 1)` mod `2 ^ m`: since `k ≤ st ⇒ k.unpair.2 ≤ k ≤ st`,
  -- `oracleTbl A (st + 1) % 2 ^ m = oracleTbl A m`!
  have hmem : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      (Nat.Partrec.Code.ofNatCode p.1.1.2).evaln p.2.unpair.1
        (Nat.pair (Nat.pair p.2.unpair.2 (p.1.1.1.2 % 2 ^ p.2.unpair.2)) p.1.2)) :=
    primrec_uEvaln_raw.comp (Primrec.pair
      (Primrec.pair Primrec.snd
        (Primrec.nat_mod.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (primrec_pow.comp (Primrec.const 2)
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)))
  have hr : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => List.range (q.1.1.1 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hf := primrec_list_foldr' hr (Primrec.const (none : Option ℕ))
    (primrec_option_casesOn'
      (hmem.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp Primrec.snd))
  refine hf.of_eq fun q => ?_
  have hfold : ∀ (l : List ℕ) (g : ℕ → Option ℕ),
      l.foldr (fun k acc => Option.casesOn (motive := fun _ => Option ℕ) (g k) acc some) none =
        l.findSome? g := by
    intro l g
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.findSome?_cons]
      cases g x <;> simp [ih]
  simpa [Nat.div_one] using hfold (List.range (q.1.1.1 + 1))
    (fun k => (Nat.Partrec.Code.ofNatCode q.1.2).evaln k.unpair.1
      (Nat.pair (Nat.pair k.unpair.2 (q.1.1.2 % 2 ^ k.unpair.2)) q.2))

private lemma oracleTbl_lt_pow (A : Set ℕ) (n : ℕ) : oracleTbl A n < 2 ^ n := by
  induction n with
  | zero => simp [oracleTbl]
  | succ j ih =>
    change oracleTbl A j + oracleBit A j * 2 ^ j < 2 ^ (j + 1)
    have hb := oracleBit_lt_two A j
    have : oracleBit A j * 2 ^ j ≤ 2 ^ j := by nlinarith [Nat.one_le_pow j 2 (by norm_num)]
    rw [pow_succ]; omega

private lemma oracleTbl_mod_pow (A : Set ℕ) {m N : ℕ} (hmN : m ≤ N) :
    oracleTbl A N % 2 ^ m = oracleTbl A m := by
  induction N with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.1 hmN
    subst hm0; simp [oracleTbl]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · change (oracleTbl A k + oracleBit A k * 2 ^ k) % 2 ^ m = oracleTbl A m
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hmk
      rw [hq, show oracleBit A k * (2 ^ m * q) = 2 ^ m * (oracleBit A k * q) by ring,
        Nat.add_mul_mod_self_left]
      exact ih hmk
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      exact Nat.mod_eq_of_lt (oracleTbl_lt_pow A (k + 1))

private def haltedByRaw (st tbl c e : ℕ) : Option ℕ :=
  (List.range (st + 1)).findSome? fun k =>
    (Nat.Partrec.Code.ofNatCode c).evaln k.unpair.1
      (Nat.pair (Nat.pair k.unpair.2 (tbl % 2 ^ k.unpair.2)) e)

private lemma list_findSome_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    cases g x <;> simp [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private lemma haltedByRaw_eq_on_range (A : Set ℕ) {st N c e : ℕ} (hN : st ≤ N) :
    haltedByRaw st (oracleTbl A N) c e = haltedBy A st c e := by
  unfold haltedByRaw haltedBy uEvaln
  refine list_findSome_congr fun k hk => ?_
  have hks : k ≤ st := Nat.lt_succ_iff.1 (List.mem_range.1 hk)
  rw [oracleTbl_mod_pow A ((Nat.unpair_right_le k).trans (hks.trans hN))]

private lemma primrec_haltedByRaw :
    Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => haltedByRaw q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  refine Primrec.of_eq haltedBy_raw_primrec fun q => ?_
  simp [haltedByRaw, Nat.div_one]

private lemma exists_optimal_plain_oracle {α : Type} [Primcodable α] {a : ℕ} (ha : 2 ≤ a)
    (A : Set ℕ) : ∃ U : List (Fin a) →. α, IsOptimalPlainOracle a A U := by
  let decA := Encodable.decode (α := α)
  let decL := Encodable.decode (α := List (Fin a))
  let checkRaw : ℕ → ℕ → ℕ → ℕ → Option ℕ := fun st tbl c e =>
    match haltedByRaw st tbl c e with
    | none => none
    | some w => if (decA w).isSome then some w else none
  have hcheck_prim : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      checkRaw q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (primrec_option_casesOn' primrec_haltedByRaw (Primrec.const (none : Option ℕ))
      (Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp
          ((Primrec.decode (α := α)).comp Primrec.snd)) (Primrec.const true))
        (Primrec.option_some.comp Primrec.snd)
        (Primrec.const (none : Option ℕ)))).of_eq fun q => by
      dsimp only [checkRaw, decA]
      cases haltedByRaw q.1.1.1 q.1.1.2 q.1.2 q.2 <;> simp
  let runC : ℕ → ℕ →. ℕ := fun c e =>
    (Nat.rfind fun st =>
      Part.some ((checkRaw st (oracleTbl A st) c e).isSome)).bind fun st =>
      Part.ofOption (checkRaw st (oracleTbl A st) c e)
  have hcheck_rec : Nat.RecursiveIn (oracleSet A)
      (fun q => Part.some (Encodable.encode
        (checkRaw q.unpair.2 (oracleTbl A q.unpair.2)
          q.unpair.1.unpair.1 q.unpair.1.unpair.2))) := by
    have htbl : Nat.RecursiveIn (oracleSet A) (fun q => Part.some (oracleTbl A q.unpair.2)) :=
      ((recursiveIn_oracleTbl A).comp
        (Primrec.nat_iff.1 (Primrec.snd.comp Primrec.unpair)).recursiveIn).of_eq fun q => by
          ext v; simp
    have h2 : Primrec₂ (fun q tbl : ℕ => Encodable.encode
        (checkRaw q.unpair.2 tbl q.unpair.1.unpair.1 q.unpair.1.unpair.2)) :=
      Primrec.encode.comp (hcheck_prim.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)
            (Primrec.fst.comp (Primrec.unpair.comp
              (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))))
          (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))))
    exact nat_recursiveIn_of_primrec_pair htbl h2
  have hpred_rec : Nat.RecursiveIn (oracleSet A)
      (fun q => Part.some (if (checkRaw q.unpair.2 (oracleTbl A q.unpair.2)
          q.unpair.1.unpair.1 q.unpair.1.unpair.2).isSome then 0 else 1)) := by
    have hdecOpt : Primrec (fun n : ℕ =>
        if ((Encodable.decode (α := Option ℕ) n).bind id).isSome = true then 0 else 1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp
        (primrec_option_bind' Primrec.decode Primrec.snd)) (Primrec.const true))
        (Primrec.const 0) (Primrec.const 1)
    refine ((Primrec.nat_iff.1 hdecOpt).recursiveIn.comp hcheck_rec).of_eq fun q => by
      ext v; simp
  have hrfind_rec : Nat.RecursiveIn (oracleSet A)
      (fun ce => Nat.rfind fun st =>
        Part.some ((checkRaw st (oracleTbl A st) ce.unpair.1 ce.unpair.2).isSome)) :=
    recursiveIn_rfind_bool (p := fun ce st =>
      (checkRaw st (oracleTbl A st) ce.unpair.1 ce.unpair.2).isSome) hpred_rec
  have hrun_rec : Nat.RecursiveIn (oracleSet A) (fun ce => runC ce.unpair.1 ce.unpair.2) := by
    have hpair := Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hrfind_rec
    have hout : Nat.RecursiveIn (oracleSet A)
        (fun q => Part.ofOption (checkRaw q.unpair.2 (oracleTbl A q.unpair.2)
          q.unpair.1.unpair.1 q.unpair.1.unpair.2)) := by
      have hd : Partrec (fun n : ℕ =>
          Part.ofOption ((Encodable.decode (α := Option ℕ) n).bind id)) :=
        Computable.ofOption (primrec_option_bind' Primrec.decode Primrec.snd).to_comp
      refine ((Partrec.nat_iff.1 hd).recursiveIn.comp hcheck_rec).of_eq fun q => by
        ext v; simp
    refine (hout.comp hpair).of_eq fun ce => ?_
    ext v
    simp only [runC, part_mem_bind_iff', part_mem_seq_iff', Part.mem_bind_iff]
    constructor
    · rintro ⟨q, ⟨g, hg, st, hst, rfl⟩, hv⟩
      rcases (Part.mem_map_iff _).1 hg with ⟨a, ha, rfl⟩
      have hae : a = ce := by simpa using ha
      subst hae
      exact ⟨st, hst, by simpa [Nat.unpair_pair] using hv⟩
    · rintro ⟨st, hst, hv⟩
      exact ⟨Nat.pair ce st,
        ⟨Nat.pair ce, (Part.mem_map_iff _).2 ⟨ce, by simp, rfl⟩, st, hst, rfl⟩,
        by simpa [Nat.unpair_pair] using hv⟩
  let U : List (Fin a) →. α := fun p =>
    (Part.ofOption (splitUnary ha p)).bind fun cp =>
      (runC cp.1 (Encodable.encode cp.2)).bind fun w => Part.ofOption (decA w)
  have hU_rec : RecursiveIn (oracleSet A) U := by
    rw [RecursiveIn]
    have hpre : Partrec (fun n : ℕ =>
        Part.ofOption ((decL n).bind fun p => (splitUnary ha p).map fun cp =>
          Nat.pair cp.1 (Encodable.encode cp.2))) :=
      (Computable.ofOption (primrec_option_bind' (Primrec.decode (α := List (Fin a)))
        (primrec_option_bind' ((primrec_splitUnary ha).comp Primrec.snd)
          (Primrec.option_some.comp (primrec_natPair.comp
            (Primrec.fst.comp Primrec.snd)
            (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))).to_comp).of_eq fun n => by
        dsimp only [decL]
        cases Encodable.decode (α := List (Fin a)) n with
        | none => rfl
        | some p => simp only [Option.bind_some]; cases splitUnary ha p <;> rfl
    have hpost : Partrec (fun w : ℕ => Part.ofOption ((decA w).map Encodable.encode)) :=
      Computable.ofOption
        (primrec_option_map' Primrec.decode (Primrec.encode.comp Primrec.snd)).to_comp
    refine ((Partrec.nat_iff.1 hpost).recursiveIn.comp
      (hrun_rec.comp (Partrec.nat_iff.1 hpre).recursiveIn)).of_eq fun n => ?_
    ext z
    cases hdn : decL n with
    | none => simp [hdn, decL]
    | some p =>
      cases hsp : splitUnary ha p with
      | none => simp [hdn, hsp, U, decL]
      | some cp =>
        simp only [U, decL, decA, hdn, hsp, Option.bind_some, Option.map_some,
          part_ofOption_some_bind]
        constructor
        · intro hz
          rcases Part.mem_bind_iff.1 hz with ⟨w, hw, hzw⟩
          rcases Part.mem_bind_iff.1 hw with ⟨ce, hce, hw'⟩
          have hceq : ce = Nat.pair cp.1 (Encodable.encode cp.2) :=
            (Option.some.inj (Part.mem_ofOption.1 hce)).symm
          subst hceq
          rw [Nat.unpair_pair] at hw'
          have hzw' := Part.mem_ofOption.1 hzw
          rcases Option.map_eq_some_iff.1 hzw' with ⟨y, hy, rfl⟩
          exact (Part.mem_map_iff Encodable.encode).2
            ⟨y, Part.mem_bind_iff.2 ⟨w, hw', Part.mem_ofOption.2 hy⟩, rfl⟩
        · intro hz
          rcases (Part.mem_map_iff Encodable.encode).1 hz with ⟨y, hy, rfl⟩
          rcases Part.mem_bind_iff.1 hy with ⟨w, hw, hyw⟩
          refine Part.mem_bind_iff.2 ⟨w, ?_, Part.mem_ofOption.2 (Option.map_eq_some_iff.2
            ⟨y, Part.mem_ofOption.1 hyw, rfl⟩)⟩
          exact Part.mem_bind_iff.2 ⟨Nat.pair cp.1 (Encodable.encode cp.2),
            Part.mem_ofOption.2 rfl, by simpa [Nat.unpair_pair] using hw⟩
  refine ⟨U, hU_rec, ?_⟩
  intro M hM
  obtain ⟨c, hcsound, hccomp⟩ := recursiveIn_exists_uEvaln A hM
  refine ⟨c + 1, fun p y hy => ?_⟩
  refine ⟨unaryCode ha c ++ p, ?_, by simp [unaryCode]; omega⟩
  have hmemf : Encodable.encode y ∈
      (fun n => Part.bind (decL n) fun a => (M a).map Encodable.encode) (Encodable.encode p) := by
    dsimp only [decL]
    rw [Encodable.encodek, part_ofOption_some_bind]
    exact (Part.mem_map_iff Encodable.encode).2 ⟨y, hy, rfl⟩
  obtain ⟨k0, hk0⟩ := hccomp (Encodable.encode p) (Encodable.encode y) hmemf
  have hex : ∃ st, (checkRaw st (oracleTbl A st) c (Encodable.encode p)).isSome = true := by
    refine ⟨k0, ?_⟩
    simp only [checkRaw, haltedByRaw_eq_on_range A le_rfl]
    have his := haltedBy_isSome_of_le (le_refl k0) hk0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 his
    obtain ⟨k1, _, hk1⟩ := haltedBy_eq_some_iff hw
    have hwf := hcsound k1 (Encodable.encode p) w hk1
    rw [Encodable.encodek, part_ofOption_some_bind, Part.mem_map_iff] at hwf
    rcases hwf with ⟨y', hy', rfl⟩
    rw [hw]; simp [decA]
  have hdom : (Nat.rfind fun st =>
      Part.some ((checkRaw st (oracleTbl A st) c (Encodable.encode p)).isSome)).Dom :=
    nat_rfind_dom_of_exists hex
  let st0 := (Nat.rfind fun st =>
      Part.some ((checkRaw st (oracleTbl A st) c (Encodable.encode p)).isSome)).get hdom
  have hst0_mem : st0 ∈ Nat.rfind fun st =>
      Part.some ((checkRaw st (oracleTbl A st) c (Encodable.encode p)).isSome) :=
    Part.get_mem hdom
  have hst0_ok : (checkRaw st0 (oracleTbl A st0) c (Encodable.encode p)).isSome = true := by
    have := (Nat.mem_rfind.1 hst0_mem).1; simpa using this
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.1 hst0_ok
  have hhb : haltedBy A st0 c (Encodable.encode p) = some w0 := by
    simp only [checkRaw, haltedByRaw_eq_on_range A le_rfl] at hw0
    cases hh : haltedBy A st0 c (Encodable.encode p) with
    | none => simp [hh] at hw0
    | some w =>
      simp only [hh] at hw0
      by_cases h : (decA w).isSome = true
      · rw [if_pos h] at hw0; exact hw0
      · rw [if_neg h] at hw0; cases hw0
  obtain ⟨k1, _, hk1⟩ := haltedBy_eq_some_iff hhb
  have hwf := hcsound k1 (Encodable.encode p) w0 hk1
  rw [Encodable.encodek, part_ofOption_some_bind, Part.mem_map_iff] at hwf
  rcases hwf with ⟨y', hy', rfl⟩
  have hyy' : y' = y := Part.mem_unique hy' hy
  subst hyy'
  simp only [U, splitUnary_append, part_ofOption_some_bind, Part.mem_bind_iff,
    Part.mem_ofOption, decA, runC]
  exact ⟨Encodable.encode y', ⟨st0, hst0_mem, by simpa using hw0⟩, Encodable.encodek y'⟩

private lemma exists_optimal_prefix_oracle {α : Type} [Primcodable α] {a : ℕ} (ha : 2 ≤ a)
    (A : Set ℕ) : ∃ U : List (Fin a) →. α, IsOptimalPrefixOracle a A U := by
  let decA := Encodable.decode (α := α)
  let decL := Encodable.decode (α := List (Fin a))
  let checkRaw : ℕ → ℕ → ℕ → ℕ → Option ℕ := fun st tbl c e =>
    match haltedByRaw st tbl c e with
    | none => none
    | some w => if (decA w).isSome then some w else none
  have hcheck_prim : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      checkRaw q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (primrec_option_casesOn' primrec_haltedByRaw (Primrec.const (none : Option ℕ))
      (Primrec.ite
        (Primrec.eq.comp (Primrec.option_isSome.comp
          ((Primrec.decode (α := α)).comp Primrec.snd)) (Primrec.const true))
        (Primrec.option_some.comp Primrec.snd)
        (Primrec.const (none : Option ℕ)))).of_eq fun q => by
      dsimp only [checkRaw, decA]
      cases haltedByRaw q.1.1.1 q.1.1.2 q.1.2 q.2 <;> simp
  let noConflict : ℕ → ℕ → ℕ → List (Fin a) → Bool := fun st tbl c p =>
    (List.range (st + 1)).all fun st' =>
      (List.range (st' + 1)).all fun e =>
        if Nat.blt st' st || Nat.blt e (Encodable.encode p) then
          match decL e with
          | none => true
          | some q =>
            if Encodable.encode q == e then
              match checkRaw st' tbl c e with
              | none => true
              | some _ => !(isPrefixBool p q || isPrefixBool q p)
            else true
        else true
  have hpref_prim : Primrec₂ (fun p q : List (Fin a) => isPrefixBool p q) := by
    have heq_p : Primrec₂ (fun p q : List (Fin a) => listEqBool p q) := by
      have : ∀ p q : List (Fin a), listEqBool p q = (if p = q then true else false) := by
        intro p q
        by_cases h : p = q
        · rw [if_pos h]; exact (listEqBool_eq_true p q).2 h
        · cases hb : listEqBool p q with
          | false => simp [h]
          | true => exact absurd ((listEqBool_eq_true p q).1 hb) h
      refine (Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)).of_eq ?_
      rintro ⟨p, q⟩; exact (this p q).symm
    have hle_p : Primrec₂ (fun p q : List (Fin a) => Nat.ble p.length q.length) := by
      refine (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
        (Primrec.const true) (Primrec.const false)).of_eq ?_
      rintro ⟨p, q⟩
      by_cases h : p.length ≤ q.length
      · rw [if_pos h]; exact (Nat.ble_eq.mpr h).symm
      · rw [if_neg h]
        cases hb : Nat.ble p.length q.length with
        | false => exact hb.symm
        | true => exact absurd (Nat.ble_eq.mp hb) h
    have htake : Primrec₂ (fun p q : List (Fin a) => q.take p.length) :=
      Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
    have hand : Primrec₂ Bool.and := by
      refine (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
        Primrec.snd (Primrec.const false)).of_eq ?_
      rintro ⟨b₁, b₂⟩; cases b₁ <;> simp
    exact hand.comp hle_p (heq_p.comp Primrec.fst htake)
  have hnc_prim : Primrec (fun q : ((ℕ × ℕ) × ℕ) × List (Fin a) =>
      noConflict q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hbool_all : ∀ {γ : Type} [Primcodable γ] {l : γ → List ℕ} {g : γ → ℕ → Bool},
        Primrec l → Primrec₂ g → Primrec (fun x => (l x).all (g x)) := by
      intro γ _ l g hl hg
      have hf := primrec_list_foldr' hl (Primrec.const true)
        (Primrec.ite (Primrec.eq.comp
          (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
          (Primrec.snd.comp Primrec.snd) (Primrec.const false))
      refine hf.of_eq fun x => ?_
      induction l x with
      | nil => rfl
      | cons y ys ih =>
        rw [List.foldr_cons, List.all_cons]; dsimp only
        rw [ih]; cases g x y <;> rfl
    refine hbool_all
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      ?_
    refine hbool_all (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
    have hcond : PrimrecPred (fun z : ((((ℕ × ℕ) × ℕ) × List (Fin a)) × ℕ) × ℕ =>
        z.1.2 < z.1.1.1.1.1 ∨ z.2 < Encodable.encode z.1.1.2) :=
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).or
      (Primrec.nat_lt.comp Primrec.snd (Primrec.encode.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    have hnot : Primrec (fun b : Bool => !b) :=
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
        (Primrec.const false) (Primrec.const true)).of_eq fun b => by cases b <;> rfl
    have hor : Primrec₂ Bool.or :=
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
        (Primrec.const true) Primrec.snd).of_eq fun ⟨b₁, b₂⟩ => by cases b₁ <;> rfl
    have hbody := primrec_option_casesOn'
      (α := ((((ℕ × ℕ) × ℕ) × List (Fin a)) × ℕ) × ℕ)
      ((Primrec.decode (α := List (Fin a))).comp Primrec.snd) (Primrec.const true)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
        (primrec_option_casesOn'
          (hcheck_prim.comp (Primrec.pair
            (Primrec.pair
              (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
                  (Primrec.fst.comp Primrec.fst))))))
              (Primrec.snd.comp (Primrec.fst.comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
            (Primrec.snd.comp Primrec.fst)))
          (Primrec.const true)
          (hnot.comp (hor.comp
            (hpref_prim.comp
              (Primrec.snd.comp (Primrec.fst.comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp Primrec.fst))
            (hpref_prim.comp
              (Primrec.snd.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.fst.comp
                (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))))))
        (Primrec.const true))
    refine (Primrec.ite hcond hbody (Primrec.const true)).of_eq fun z => ?_
    have hbc : (Nat.blt z.1.2 z.1.1.1.1.1 || Nat.blt z.2 (Encodable.encode z.1.1.2)) = true ↔
        z.1.2 < z.1.1.1.1.1 ∨ z.2 < Encodable.encode z.1.1.2 := by
      simp [Bool.or_eq_true, Nat.blt_eq]
    dsimp only
    by_cases h : z.1.2 < z.1.1.1.1.1 ∨ z.2 < Encodable.encode z.1.1.2
    · rw [if_pos h, if_pos (hbc.2 h)]
      cases hd : Encodable.decode (α := List (Fin a)) z.2 with
      | none => simp [decL, hd]
      | some q =>
        simp only [decL, hd]
        by_cases he : Encodable.encode q = z.2
        · rw [if_pos he, if_pos (beq_iff_eq.2 he)]
          cases checkRaw z.1.2 z.1.1.1.1.2 z.1.1.1.2 z.2 <;> rfl
        · rw [if_neg he, if_neg (by intro hb; exact he (beq_iff_eq.1 hb))]
    · rw [if_neg h]
      cases hb : (Nat.blt z.1.2 z.1.1.1.1.1 || Nat.blt z.2 (Encodable.encode z.1.1.2)) with
      | false => simp
      | true => exact absurd (hbc.1 hb) h
  let stagePred : ℕ → ℕ → ℕ → ℕ → Bool := fun st tbl c e =>
    Nat.ble e st && (checkRaw st tbl c e).isSome
  let runPF : ℕ → List (Fin a) →. ℕ := fun c p =>
    (Nat.rfind fun st =>
      Part.some (stagePred st (oracleTbl A st) c (Encodable.encode p))).bind fun st =>
      if noConflict st (oracleTbl A st) c p then
        Part.ofOption (checkRaw st (oracleTbl A st) c (Encodable.encode p))
      else Part.none
  have hsp_rec : Nat.RecursiveIn (oracleSet A)
      (fun q => Part.some (if stagePred q.unpair.2 (oracleTbl A q.unpair.2)
          q.unpair.1.unpair.1 q.unpair.1.unpair.2 then 0 else 1)) := by
    have htbl : Nat.RecursiveIn (oracleSet A) (fun q => Part.some (oracleTbl A q.unpair.2)) :=
      ((recursiveIn_oracleTbl A).comp
        (Primrec.nat_iff.1 (Primrec.snd.comp Primrec.unpair)).recursiveIn).of_eq fun q => by
          ext v; simp
    have h2 : Primrec₂ (fun q tbl : ℕ =>
        if q.unpair.1.unpair.2 ≤ q.unpair.2 ∧
          (checkRaw q.unpair.2 tbl q.unpair.1.unpair.1 q.unpair.1.unpair.2).isSome = true
        then 0 else 1) :=
      Primrec.ite
        ((Primrec.nat_le.comp
          (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).and
        (Primrec.eq.comp
          (Primrec.option_isSome.comp (hcheck_prim.comp
            (Primrec.pair
              (Primrec.pair
                (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)
                (Primrec.fst.comp (Primrec.unpair.comp
                  (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))))
              (Primrec.snd.comp (Primrec.unpair.comp
                (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))))))
          (Primrec.const true)))
        (Primrec.const 0) (Primrec.const 1)
    refine (nat_recursiveIn_of_primrec_pair htbl h2).of_eq fun q => ?_
    simp only [stagePred, Bool.and_eq_true, Nat.ble_eq]
  have hrfind_rec : Nat.RecursiveIn (oracleSet A)
      (fun ce => Nat.rfind fun st =>
        Part.some (stagePred st (oracleTbl A st) ce.unpair.1 ce.unpair.2)) :=
    recursiveIn_rfind_bool (p := fun ce st =>
      stagePred st (oracleTbl A st) ce.unpair.1 ce.unpair.2) hsp_rec
  let outOpt : ℕ → ℕ → Option ℕ := fun q tbl =>
    let ce := q.unpair.1
    let st := q.unpair.2
    (decL ce.unpair.2).bind fun p =>
      if noConflict st tbl ce.unpair.1 p then checkRaw st tbl ce.unpair.1 ce.unpair.2 else none
  have hout_prim : Primrec₂ outOpt :=
    primrec_option_bind'
      (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))))
      (Primrec.ite
        (Primrec.eq.comp
          (hnc_prim.comp (Primrec.pair
            (Primrec.pair
              (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.snd.comp Primrec.fst))
              (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp
                (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))))
            Primrec.snd))
          (Primrec.const true))
        (hcheck_prim.comp (Primrec.pair
          (Primrec.pair
            (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp
              (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))))
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp
            (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))))))
        (Primrec.const none))
  let U : List (Fin a) →. α := fun p =>
    (Part.ofOption (splitUnary ha p)).bind fun cp =>
      (runPF cp.1 cp.2).bind fun w => Part.ofOption (decA w)
  have hU_rec : RecursiveIn (oracleSet A) U := by
    rw [RecursiveIn]
    have htbl : Nat.RecursiveIn (oracleSet A) (fun q => Part.some (oracleTbl A q.unpair.2)) :=
      ((recursiveIn_oracleTbl A).comp
        (Primrec.nat_iff.1 (Primrec.snd.comp Primrec.unpair)).recursiveIn).of_eq fun q => by
          ext v; simp
    have hout_enc : Nat.RecursiveIn (oracleSet A)
        (fun q => Part.some (Encodable.encode (outOpt q (oracleTbl A q.unpair.2)))) :=
      nat_recursiveIn_of_primrec_pair htbl (Primrec.encode.comp hout_prim).to₂
    have hout_part : Nat.RecursiveIn (oracleSet A)
        (fun q => Part.ofOption (outOpt q (oracleTbl A q.unpair.2))) := by
      have hd : Partrec (fun n : ℕ =>
          Part.ofOption ((Encodable.decode (α := Option ℕ) n).bind id)) :=
        Computable.ofOption (primrec_option_bind' Primrec.decode Primrec.snd).to_comp
      exact ((Partrec.nat_iff.1 hd).recursiveIn.comp hout_enc).of_eq fun q => by
        simp
    have hpair := Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hrfind_rec
    have hrun := hout_part.comp hpair
    have hpre : Partrec (fun n : ℕ =>
        Part.ofOption ((decL n).bind fun p => (splitUnary ha p).map fun cp =>
          Nat.pair cp.1 (Encodable.encode cp.2))) :=
      (Computable.ofOption (primrec_option_bind' (Primrec.decode (α := List (Fin a)))
        (primrec_option_bind' ((primrec_splitUnary ha).comp Primrec.snd)
          (Primrec.option_some.comp (primrec_natPair.comp
            (Primrec.fst.comp Primrec.snd)
            (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))))).to_comp).of_eq fun n => by
        dsimp only [decL]
        cases Encodable.decode (α := List (Fin a)) n with
        | none => rfl
        | some p => simp only [Option.bind_some]; cases splitUnary ha p <;> rfl
    have hpost : Partrec (fun w : ℕ => Part.ofOption ((decA w).map Encodable.encode)) :=
      Computable.ofOption
        (primrec_option_map' Primrec.decode (Primrec.encode.comp Primrec.snd)).to_comp
    refine ((Partrec.nat_iff.1 hpost).recursiveIn.comp
      (hrun.comp (Partrec.nat_iff.1 hpre).recursiveIn)).of_eq fun n => ?_
    ext z
    cases hdn : decL n with
    | none => simp [hdn, decL]
    | some p =>
      cases hsp : splitUnary ha p with
      | none => simp [hdn, hsp, U, decL]
      | some cp =>
        simp only [U, decL, decA, hdn, hsp, Option.bind_some, Option.map_some,
          part_ofOption_some_bind, runPF]
        constructor
        · intro hz
          rcases Part.mem_bind_iff.1 hz with ⟨w, hw, hzw⟩
          rcases Part.mem_bind_iff.1 hw with ⟨ce, hce, hw1⟩
          have hceq : ce = Nat.pair cp.1 (Encodable.encode cp.2) :=
            (Option.some.inj (Part.mem_ofOption.1 hce)).symm
          subst hceq
          rcases Part.mem_bind_iff.1 hw1 with ⟨q, hq, hw2⟩
          rcases part_mem_seq_iff'.1 hq with ⟨g, hg, st, hst, rfl⟩
          rcases (Part.mem_map_iff Nat.pair).1 hg with ⟨u, hu, rfl⟩
          have hue : u = Nat.pair cp.1 (Encodable.encode cp.2) := Part.mem_some_iff.1 hu
          subst hue
          have hw2' := Part.mem_ofOption.1 hw2
          simp only [outOpt, Nat.unpair_pair, decL, Encodable.encodek, Option.bind_some] at hw2'
          rcases Option.map_eq_some_iff.1 (Part.mem_ofOption.1 hzw) with ⟨y, hy, rfl⟩
          refine (Part.mem_map_iff Encodable.encode).2
            ⟨y, Part.mem_bind_iff.2 ⟨w, Part.mem_bind_iff.2 ⟨st,
              by simpa [Nat.unpair_pair] using hst, ?_⟩, Part.mem_ofOption.2 hy⟩, rfl⟩
          by_cases hnc : noConflict st (oracleTbl A st) cp.1 cp.2 = true
          · rw [if_pos hnc] at hw2' ⊢; exact Part.mem_ofOption.2 hw2'
          · rw [if_neg hnc] at hw2'; cases hw2'
        · intro hz
          rcases (Part.mem_map_iff Encodable.encode).1 hz with ⟨y, hy, rfl⟩
          rcases Part.mem_bind_iff.1 hy with ⟨w, hw, hyw⟩
          rcases Part.mem_bind_iff.1 hw with ⟨st, hst, hw'⟩
          refine Part.mem_bind_iff.2 ⟨w, Part.mem_bind_iff.2
            ⟨Nat.pair cp.1 (Encodable.encode cp.2), Part.mem_ofOption.2 rfl,
              Part.mem_bind_iff.2 ⟨Nat.pair (Nat.pair cp.1 (Encodable.encode cp.2)) st,
                part_mem_seq_iff'.2 ⟨Nat.pair (Nat.pair cp.1 (Encodable.encode cp.2)),
                  (Part.mem_map_iff Nat.pair).2 ⟨_, Part.mem_some _, rfl⟩,
                  st, by simpa [Nat.unpair_pair] using hst, rfl⟩, ?_⟩⟩,
            Part.mem_ofOption.2 (Option.map_eq_some_iff.2 ⟨y, Part.mem_ofOption.1 hyw, rfl⟩)⟩
          refine Part.mem_ofOption.2 ?_
          simp only [outOpt, Nat.unpair_pair, decL, Encodable.encodek, Option.bind_some]
          by_cases hnc : noConflict st (oracleTbl A st) cp.1 cp.2 = true
          · rw [if_pos hnc] at hw' ⊢; exact Part.mem_ofOption.1 hw'
          · rw [if_neg hnc] at hw'; exact False.elim (Part.notMem_none _ hw')
  have hU_pf : IsPrefixFree a U := by
    intro p₁ p₂ hd₁ hd₂ hpfx
    obtain ⟨y₁, hy₁⟩ := Part.dom_iff_mem.1 hd₁
    obtain ⟨y₂, hy₂⟩ := Part.dom_iff_mem.1 hd₂
    simp only [U, Part.mem_bind_iff, Part.mem_ofOption] at hy₁ hy₂
    rcases hy₁ with ⟨⟨c₁, t₁⟩, hsp₁, w₁, hpf₁, _⟩
    rcases hy₂ with ⟨⟨c₂, t₂⟩, hsp₂, w₂, hpf₂, _⟩
    have ⟨hceq, htpfx⟩ := splitUnary_prefix_unique ha hsp₁ hsp₂ hpfx
    subst hceq
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      simp only [runPF, Part.mem_bind_iff] at hpf₁ hpf₂
      rcases hpf₁ with ⟨st₁, hst₁, hw₁⟩
      rcases hpf₂ with ⟨st₂, hst₂, hw₂⟩
      have hnc₁ : noConflict st₁ (oracleTbl A st₁) c₁ t₁ = true := by
        by_cases h : noConflict st₁ (oracleTbl A st₁) c₁ t₁ = true
        · exact h
        · rw [if_neg h] at hw₁; exact False.elim (Part.notMem_none _ hw₁)
      have hnc₂ : noConflict st₂ (oracleTbl A st₂) c₁ t₂ = true := by
        by_cases h : noConflict st₂ (oracleTbl A st₂) c₁ t₂ = true
        · exact h
        · rw [if_neg h] at hw₂; exact False.elim (Part.notMem_none _ hw₂)
      have hs₁ : Encodable.encode t₁ ≤ st₁ ∧
          (checkRaw st₁ (oracleTbl A st₁) c₁ (Encodable.encode t₁)).isSome = true := by
        have h := (Part.mem_some_iff.1 (Nat.mem_rfind.1 hst₁).1).symm
        simp only [stagePred, Bool.and_eq_true, Nat.ble_eq] at h
        exact h
      have hs₂ : Encodable.encode t₂ ≤ st₂ ∧
          (checkRaw st₂ (oracleTbl A st₂) c₁ (Encodable.encode t₂)).isSome = true := by
        have h := (Part.mem_some_iff.1 (Nat.mem_rfind.1 hst₂).1).symm
        simp only [stagePred, Bool.and_eq_true, Nat.ble_eq] at h
        exact h
      have hene : Encodable.encode t₁ ≠ Encodable.encode t₂ :=
        fun h => hne (Encodable.encode_injective h)
      have hconflict : ∀ {stS stB : ℕ} {tS tB : List (Fin a)},
          noConflict stB (oracleTbl A stB) c₁ tB = true →
          stS ≤ stB → Encodable.encode tS ≤ stS →
          (stS < stB ∨ Encodable.encode tS < Encodable.encode tB) →
          (checkRaw stS (oracleTbl A stS) c₁ (Encodable.encode tS)).isSome = true →
          (tB <+: tS ∨ tS <+: tB) → False := by
        intro stS stB tS tB hnc hle hleE hlt hchk hcmp
        have h1 := (List.all_eq_true.1 hnc) stS (List.mem_range.2 (Nat.lt_succ_of_le hle))
        have h2 := (List.all_eq_true.1 h1) (Encodable.encode tS)
          (List.mem_range.2 (Nat.lt_succ_of_le hleE))
        have hcond :
            (Nat.blt stS stB || Nat.blt (Encodable.encode tS) (Encodable.encode tB)) = true := by
          simp [Bool.or_eq_true, Nat.blt_eq, hlt]
        rw [if_pos hcond] at h2
        simp only [decL, Encodable.encodek, beq_self_eq_true, ↓reduceIte] at h2
        have hce : checkRaw stS (oracleTbl A stB) c₁ (Encodable.encode tS) =
            checkRaw stS (oracleTbl A stS) c₁ (Encodable.encode tS) := by
          simp only [checkRaw, haltedByRaw_eq_on_range A hle, haltedByRaw_eq_on_range A le_rfl]
        rw [hce] at h2
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hchk
        rw [hw] at h2
        have hpor : (isPrefixBool tB tS || isPrefixBool tS tB) = true := by
          simp only [Bool.or_eq_true, isPrefixBool_eq_true]; exact hcmp
        simp [hpor] at h2
      rcases lt_trichotomy st₁ st₂ with hlt | heq | hgt
      · exact hconflict hnc₂ hlt.le hs₁.1 (Or.inl hlt) hs₁.2 (Or.inr htpfx)
      · subst heq
        rcases lt_or_gt_of_ne hene with hlt | hgt
        · exact hconflict hnc₂ le_rfl hs₁.1 (Or.inr hlt) hs₁.2 (Or.inr htpfx)
        · exact hconflict hnc₁ le_rfl hs₂.1 (Or.inr hgt) hs₂.2 (Or.inl htpfx)
      · exact hconflict hnc₁ hgt.le hs₂.1 (Or.inl hgt) hs₂.2 (Or.inl htpfx)
    subst ht_eq
    have hlen : p₁.length = p₂.length := by
      have hlen_sp : ∀ {p : List (Fin a)} {c : ℕ} {t : List (Fin a)},
          splitUnary ha p = some (c, t) → p.length = c + 1 + t.length := by
        intro p
        induction p with
        | nil => intro _ _ h; simp [splitUnary] at h
        | cons d r ih =>
          intro c t h
          simp only [splitUnary] at h
          by_cases h0 : d.1 = 0
          · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; simp; omega
          · by_cases h1 : d.1 = 1
            · rw [if_neg h0, if_pos h1] at h
              cases hr : splitUnary ha r with
              | none => simp [hr] at h
              | some ct =>
                rcases ct with ⟨m, tl⟩
                rw [hr] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have := ih hr; simp; omega
            · simp [h0, h1] at h
      rw [hlen_sp hsp₁, hlen_sp hsp₂]
    rcases hpfx with ⟨s, hs⟩
    have hs0 : s = [] := by
      have := congrArg List.length hs; simp [hlen] at this; exact this
    simpa [hs0] using hs
  refine ⟨U, hU_rec, hU_pf, ?_⟩
  intro M hM hMpf
  obtain ⟨c, hcsound, hccomp⟩ := recursiveIn_exists_uEvaln A hM
  refine ⟨c + 1, fun p y hy => ?_⟩
  refine ⟨unaryCode ha c ++ p, ?_, by simp [unaryCode]; omega⟩
  have hmemf : Encodable.encode y ∈
      (fun n => Part.bind (decL n) fun a => (M a).map Encodable.encode) (Encodable.encode p) := by
    dsimp only [decL]
    rw [Encodable.encodek, part_ofOption_some_bind]
    exact (Part.mem_map_iff Encodable.encode).2 ⟨y, hy, rfl⟩
  obtain ⟨k0, hk0⟩ := hccomp (Encodable.encode p) (Encodable.encode y) hmemf
  have hex : ∃ st, stagePred st (oracleTbl A st) c (Encodable.encode p) = true := by
    let st := max k0 (Encodable.encode p)
    refine ⟨st, ?_⟩
    simp only [stagePred, Bool.and_eq_true, Nat.ble_eq, checkRaw, haltedByRaw_eq_on_range A le_rfl]
    refine ⟨le_max_right _ _, ?_⟩
    have his := haltedBy_isSome_of_le (le_max_left k0 (Encodable.encode p)) hk0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 his
    obtain ⟨k1, _, hk1⟩ := haltedBy_eq_some_iff hw
    have hwf := hcsound k1 (Encodable.encode p) w hk1
    rw [Encodable.encodek, part_ofOption_some_bind, Part.mem_map_iff] at hwf
    rcases hwf with ⟨y', _, rfl⟩
    rw [hw]; simp [decA]
  have hdom : (Nat.rfind fun st =>
      Part.some (stagePred st (oracleTbl A st) c (Encodable.encode p))).Dom :=
    nat_rfind_dom_of_exists hex
  let st0 := (Nat.rfind fun st =>
      Part.some (stagePred st (oracleTbl A st) c (Encodable.encode p))).get hdom
  have hst0_mem := Part.get_mem hdom
  have hst0_ok : (checkRaw st0 (oracleTbl A st0) c (Encodable.encode p)).isSome = true := by
    have h := (Part.mem_some_iff.1 (Nat.mem_rfind.1 hst0_mem).1).symm
    simp only [stagePred, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.1 hst0_ok
  have hhb : haltedBy A st0 c (Encodable.encode p) = some w0 := by
    simp only [checkRaw, haltedByRaw_eq_on_range A le_rfl] at hw0
    cases hh : haltedBy A st0 c (Encodable.encode p) with
    | none => simp [hh] at hw0
    | some w =>
      simp only [hh] at hw0
      by_cases h : (decA w).isSome = true
      · rw [if_pos h] at hw0; exact hw0
      · rw [if_neg h] at hw0; cases hw0
  obtain ⟨k1, _, hk1⟩ := haltedBy_eq_some_iff hhb
  have hwf := hcsound k1 (Encodable.encode p) w0 hk1
  rw [Encodable.encodek, part_ofOption_some_bind, Part.mem_map_iff] at hwf
  rcases hwf with ⟨y', hy', rfl⟩
  have hyy' : y' = y := Part.mem_unique hy' hy
  subst hyy'
  have hnc0 : noConflict st0 (oracleTbl A st0) c p = true := by
    unfold noConflict
    rw [List.all_eq_true]
    intro st' hst'
    have hst'le : st' ≤ st0 := Nat.lt_succ_iff.1 (List.mem_range.1 hst')
    rw [List.all_eq_true]
    intro e he
    split_ifs with hcond
    · cases hde : decL e with
      | none => rfl
      | some q =>
        dsimp only
        by_cases heq_enc : (Encodable.encode q == e) = true
        · rw [if_pos heq_enc]
          have he_eq : e = Encodable.encode q := (beq_iff_eq.1 heq_enc).symm
          simp only [checkRaw, haltedByRaw_eq_on_range A hst'le]
          cases hh : haltedBy A st' c e with
          | none => rfl
          | some w =>
            dsimp only
            by_cases hda : (decA w).isSome = true
            · rw [if_pos hda]
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
              obtain ⟨k2, _, hk2⟩ := haltedBy_eq_some_iff hh
              have hfq := hcsound k2 e w hk2
              rw [show Encodable.decode e = some q from hde,
                part_ofOption_some_bind, Part.mem_map_iff] at hfq
              rcases hfq with ⟨yq, hyq, _⟩
              have hqne : q ≠ p := by
                intro heq; subst heq
                subst he_eq
                simp only [Bool.or_eq_true, Nat.blt_eq] at hcond
                rcases hcond with hlt | hlt
                · have hno := (Nat.mem_rfind.1 hst0_mem).2 hlt
                  have hsp' : stagePred st' (oracleTbl A st') c (Encodable.encode q) = true := by
                    simp only [stagePred, Bool.and_eq_true, Nat.ble_eq, checkRaw,
                      haltedByRaw_eq_on_range A le_rfl, hh, hda, ↓reduceIte, Option.isSome_some,
                      and_true]
                    exact Nat.lt_succ_iff.1 (List.mem_range.1 he)
                  simp [hsp'] at hno
                · exact (lt_irrefl _ hlt).elim
              have hnp1 : ¬ (p <+: q) := fun h =>
                hqne (hMpf p q (Part.dom_iff_mem.2 ⟨y', hy'⟩) (Part.dom_iff_mem.2 ⟨yq, hyq⟩) h).symm
              have hnp2 : ¬ (q <+: p) := fun h =>
                hqne (hMpf q p (Part.dom_iff_mem.2 ⟨yq, hyq⟩) (Part.dom_iff_mem.2 ⟨y', hy'⟩) h)
              constructor
              · cases hb : isPrefixBool p q with
                | false => rfl
                | true => exact absurd ((isPrefixBool_eq_true _ _).1 hb) hnp1
              · cases hb : isPrefixBool q p with
                | false => rfl
                | true => exact absurd ((isPrefixBool_eq_true _ _).1 hb) hnp2
            · rw [if_neg hda]
        · rw [if_neg heq_enc]
    · rfl
  simp only [U, splitUnary_append, part_ofOption_some_bind, Part.mem_bind_iff,
    Part.mem_ofOption, decA, runPF]
  exact ⟨Encodable.encode y', ⟨st0, hst0_mem, by simp [hnc0, hw0]⟩, Encodable.encodek y'⟩

-- 2. Prefix-free base-`a` encoder (`O(log r)` overhead) for complexity upper bounds

private def baseDigits {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : List (Fin a) :=
  (Nat.digits a n).map fun d => ⟨d % a, Nat.mod_lt d (by omega)⟩

private def fromDigits {a : ℕ} (ds : List (Fin a)) : ℕ :=
  ds.foldr (fun d acc => d.1 + a * acc) 0

private lemma fromDigits_baseDigits {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    fromDigits (baseDigits ha n) = n := by
  have hlt : ∀ d ∈ Nat.digits a n, d < a := fun d hd => Nat.digits_lt_base (by omega) hd
  have hgen : ∀ l : List ℕ, (∀ d ∈ l, d < a) →
      fromDigits (l.map fun d => (⟨d % a, Nat.mod_lt d (by omega)⟩ : Fin a)) =
        Nat.ofDigits a l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hd
      simp only [List.map_cons, Nat.ofDigits_cons]
      change d % a + a * fromDigits _ = _
      have hd0 : d < a := hd d List.mem_cons_self
      rw [Nat.mod_eq_of_lt hd0, ih fun x hx => hd x (List.mem_cons_of_mem _ hx)]
  rw [baseDigits, hgen _ hlt, Nat.ofDigits_digits]

private lemma baseDigits_length_le {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (baseDigits ha n).length ≤ Nat.log a n + 1 := by
  simp only [baseDigits, List.length_map]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.length_digits a n (by omega) hn]

private def binDigits {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : List (Fin a) :=
  (Nat.digits 2 n).map fun d => ⟨d % 2, by omega⟩

private def fromBinDigits {a : ℕ} (ds : List (Fin a)) : ℕ :=
  ds.foldr (fun d acc => d.1 + 2 * acc) 0

private lemma fromBinDigits_binDigits {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    fromBinDigits (binDigits ha n) = n := by
  have hlt : ∀ d ∈ Nat.digits 2 n, d < 2 := fun d hd => Nat.digits_lt_base (by norm_num) hd
  have hgen : ∀ l : List ℕ, (∀ d ∈ l, d < 2) →
      fromBinDigits (l.map fun d => (⟨d % 2, by omega⟩ : Fin a)) = Nat.ofDigits 2 l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hd
      simp only [List.map_cons, Nat.ofDigits_cons]
      change d % 2 + 2 * fromBinDigits _ = _
      rw [Nat.mod_eq_of_lt (hd d List.mem_cons_self),
        ih fun x hx => hd x (List.mem_cons_of_mem _ hx)]
  rw [binDigits, hgen _ hlt, Nat.ofDigits_digits]

private lemma binDigits_length_le {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (binDigits ha n).length ≤ Nat.log 2 n + 1 := by
  simp only [binDigits, List.length_map]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.length_digits 2 n (by norm_num) hn]

private def selfDelimNat {a : ℕ} (ha : 2 ≤ a) (n : ℕ) : List (Fin a) :=
  unaryCode ha (binDigits ha n).length ++ binDigits ha n

private def splitSelfDelimNat {a : ℕ} (ha : 2 ≤ a) (p : List (Fin a)) :
    Option (ℕ × List (Fin a)) :=
  (splitUnary ha p).bind fun ⟨len, rest⟩ =>
    if len ≤ rest.length then some (fromBinDigits (rest.take len), rest.drop len) else none

private lemma splitSelfDelimNat_append {a : ℕ} (ha : 2 ≤ a) (n : ℕ) (tl : List (Fin a)) :
    splitSelfDelimNat ha (selfDelimNat ha n ++ tl) = some (n, tl) := by
  unfold selfDelimNat splitSelfDelimNat
  rw [List.append_assoc, splitUnary_append]
  simp [fromBinDigits_binDigits]

private lemma splitSelfDelimNat_prefix_unique {a : ℕ} (ha : 2 ≤ a) {p q : List (Fin a)}
    {n₁ n₂ : ℕ} {t₁ t₂ : List (Fin a)}
    (h1 : splitSelfDelimNat ha p = some (n₁, t₁))
    (h2 : splitSelfDelimNat ha q = some (n₂, t₂))
    (hpq : p <+: q) : n₁ = n₂ ∧ t₁ <+: t₂ := by
  unfold splitSelfDelimNat at h1 h2
  cases hs1 : splitUnary ha p with
  | none => simp [hs1] at h1
  | some r1 =>
    cases hs2 : splitUnary ha q with
    | none => simp [hs2] at h2
    | some r2 =>
      rcases r1 with ⟨l1, s1⟩; rcases r2 with ⟨l2, s2⟩
      simp only [hs1, hs2, Option.bind_some] at h1 h2
      rcases splitUnary_prefix_unique ha hs1 hs2 hpq with ⟨hl, ⟨u, hu⟩⟩
      subst hl; subst hu
      by_cases c1 : l1 ≤ s1.length
      · have c2 : l1 ≤ (s1 ++ u).length := by simp only [List.length_append]; omega
        rw [if_pos c1] at h1; rw [if_pos c2] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨by rw [List.take_append_of_le_length c1],
          ⟨u, by rw [List.drop_append_of_le_length c1]⟩⟩
      · rw [if_neg c1] at h1; cases h1

private lemma primrec_splitSelfDelimNat {a : ℕ} (ha : 2 ≤ a) :
    Primrec (splitSelfDelimNat ha) :=
  primrec_option_bind' (primrec_splitUnary ha)
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.pair
        ((primrec_list_foldr'
          (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
          (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))))
        (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none))

private def encSigned {a : ℕ} (ha : 2 ≤ a) (s : Bool × ℕ) : List (Fin a) :=
  (if s.1 then oneDig ha else zeroDig ha) ::
    (selfDelimNat ha (baseDigits ha s.2).length ++ baseDigits ha s.2)

private def splitSigned {a : ℕ} (ha : 2 ≤ a) :
    List (Fin a) → Option ((Bool × ℕ) × List (Fin a))
  | [] => none
  | sd :: rest =>
    (splitSelfDelimNat ha rest).bind fun ⟨len, r2⟩ =>
      if len ≤ r2.length then
        some ((if sd.1 = 0 then false else true, fromDigits (r2.take len)), r2.drop len)
      else none

private lemma splitSigned_append {a : ℕ} (ha : 2 ≤ a) (s : Bool × ℕ) (tl : List (Fin a)) :
    splitSigned ha (encSigned ha s ++ tl) = some (s, tl) := by
  rcases s with ⟨b, n⟩
  unfold encSigned splitSigned
  rw [List.cons_append, List.append_assoc]
  dsimp only
  rw [splitSelfDelimNat_append]
  cases b <;> simp [zeroDig, oneDig, fromDigits_baseDigits]

private lemma splitSigned_prefix_unique {a : ℕ} (ha : 2 ≤ a) {p q : List (Fin a)}
    {s₁ s₂ : Bool × ℕ} {t₁ t₂ : List (Fin a)}
    (h1 : splitSigned ha p = some (s₁, t₁)) (h2 : splitSigned ha q = some (s₂, t₂))
    (hpq : p <+: q) : s₁ = s₂ ∧ t₁ <+: t₂ := by
  cases p with
  | nil => simp [splitSigned] at h1
  | cons d₁ r₁ =>
    rcases hpq with ⟨u, hu⟩
    rw [List.cons_append] at hu
    subst hu
    simp only [splitSigned] at h1 h2
    cases hs1 : splitSelfDelimNat ha r₁ with
    | none => simp [hs1] at h1
    | some x1 =>
      cases hs2 : splitSelfDelimNat ha (r₁ ++ u) with
      | none => simp [hs2] at h2
      | some x2 =>
        rcases x1 with ⟨l1, s1⟩; rcases x2 with ⟨l2, s2⟩
        simp only [hs1, hs2, Option.bind_some] at h1 h2
        rcases splitSelfDelimNat_prefix_unique ha hs1 hs2 ⟨u, rfl⟩ with ⟨hl, ⟨v, hv⟩⟩
        subst hl; subst hv
        by_cases c1 : l1 ≤ s1.length
        · have c2 : l1 ≤ (s1 ++ v).length := by simp only [List.length_append]; omega
          rw [if_pos c1] at h1; rw [if_pos c2] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩
          rcases h2 with ⟨rfl, rfl⟩
          exact ⟨by rw [List.take_append_of_le_length c1],
            ⟨v, by rw [List.drop_append_of_le_length c1]⟩⟩
        · rw [if_neg c1] at h1; cases h1

private lemma primrec_splitSigned {a : ℕ} (ha : 2 ≤ a) :
    Primrec (splitSigned ha) :=
  (primrec_list_casesOn' Primrec.id (Primrec.const (none : Option ((Bool × ℕ) × List (Fin a))))
    (primrec_option_bind' ((primrec_splitSelfDelimNat ha).comp (Primrec.snd.comp Primrec.snd))
      (Primrec.ite
        (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.option_some.comp (Primrec.pair
          (Primrec.pair
            (Primrec.ite (Primrec.eq.comp (Primrec.fin_val.comp
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const 0))
              (Primrec.const false) (Primrec.const true))
            ((primrec_fromDigits a).comp (Primrec.list_take.comp
              (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
          (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
        (Primrec.const (none : Option ((Bool × ℕ) × List (Fin a))))))).of_eq fun p => by
    cases p <;> rfl

private lemma encSigned_length_le {a : ℕ} (ha : 2 ≤ a) (s : Bool × ℕ) :
    (encSigned ha s).length ≤
      (Nat.log a s.2 + 1) + 2 * (Nat.log 2 (Nat.log a s.2 + 1) + 1) + 2 := by
  have hd := baseDigits_length_le ha s.2
  have hb := binDigits_length_le ha (baseDigits ha s.2).length
  have hlog : Nat.log 2 (baseDigits ha s.2).length ≤ Nat.log 2 (Nat.log a s.2 + 1) :=
    Nat.log_mono_right hd
  simp only [encSigned, selfDelimNat, unaryCode, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  omega

private lemma splitUnary_append_right {a : ℕ} (ha : 2 ≤ a)
    {l r w : List (Fin a)} {n : ℕ} (h : splitUnary ha l = some (n, r)) :
    splitUnary ha (l ++ w) = some (n, r ++ w) := by
  induction l generalizing n r with
  | nil => simp [splitUnary] at h
  | cons c cs ih =>
    simp only [List.cons_append, splitUnary] at h ⊢
    by_cases h0 : c.1 = 0
    · rw [if_pos h0] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · rw [if_neg h0] at h ⊢
      by_cases h1 : c.1 = 1
      · rw [if_pos h1] at h ⊢
        cases hcs : splitUnary ha cs with
        | none => simp [hcs] at h
        | some ab =>
          rw [hcs] at h
          rcases ab with ⟨m, tl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [ih hcs]
      · rw [if_neg h1] at h; cases h

private lemma splitSelfDelimNat_append_right {a : ℕ} (ha : 2 ≤ a)
    {l r w : List (Fin a)} {n : ℕ} (h : splitSelfDelimNat ha l = some (n, r)) :
    splitSelfDelimNat ha (l ++ w) = some (n, r ++ w) := by
  unfold splitSelfDelimNat at h ⊢
  cases hu : splitUnary ha l with
  | none => simp [hu] at h
  | some lr =>
    rcases lr with ⟨len, rest⟩
    rw [hu, Option.bind_some] at h
    rw [splitUnary_append_right ha hu, Option.bind_some]
    dsimp only at h ⊢
    by_cases cl : len ≤ rest.length
    · rw [if_pos cl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [if_pos (by simp only [List.length_append]; omega), List.take_append_of_le_length cl,
        List.drop_append_of_le_length cl]
    · rw [if_neg cl] at h; cases h

private lemma splitSigned_append_right {a : ℕ} (ha : 2 ≤ a)
    {l r w : List (Fin a)} {s : Bool × ℕ} (h : splitSigned ha l = some (s, r)) :
    splitSigned ha (l ++ w) = some (s, r ++ w) := by
  cases l with
  | nil => simp [splitSigned] at h
  | cons d rr =>
    simp only [List.cons_append, splitSigned] at h ⊢
    cases hs : splitSelfDelimNat ha rr with
    | none => simp [hs] at h
    | some nr =>
      rcases nr with ⟨len, r2⟩
      rw [hs, Option.bind_some] at h
      rw [splitSelfDelimNat_append_right ha hs, Option.bind_some]
      dsimp only at h ⊢
      by_cases cl : len ≤ r2.length
      · rw [if_pos cl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [if_pos (by simp only [List.length_append]; omega), List.take_append_of_le_length cl,
          List.drop_append_of_le_length cl]
      · rw [if_neg cl] at h; cases h

private def encTruncMach {a : ℕ} (ha : 2 ≤ a) :
    List (Fin a) →. (Bool × ℕ) × (Bool × ℕ) := fun p =>
  Part.ofOption ((splitSigned ha p).bind fun ⟨s₁, r₁⟩ =>
    (splitSigned ha r₁).bind fun ⟨s₂, r₂⟩ =>
      if r₂.length = 0 then some (s₁, s₂) else none)

private lemma encTruncMach_prefixFree {a : ℕ} (ha : 2 ≤ a) :
    IsPrefixFree a (encTruncMach ha) := by
  intro p q hp hq hpq
  obtain ⟨y₁, hy₁⟩ := Part.dom_iff_mem.1 hp
  obtain ⟨y₂, hy₂⟩ := Part.dom_iff_mem.1 hq
  simp only [encTruncMach, Part.mem_ofOption] at hy₁ hy₂
  cases h1 : splitSigned ha p with
  | none => simp [h1] at hy₁
  | some x1 =>
    cases h2 : splitSigned ha q with
    | none => simp [h2] at hy₂
    | some x2 =>
      simp only [h1, h2, Option.bind_some] at hy₁ hy₂
      have ⟨_, ht1⟩ := splitSigned_prefix_unique ha h1 h2 hpq
      cases h3 : splitSigned ha x1.2 with
      | none => simp [h3] at hy₁
      | some x3 =>
        cases h4 : splitSigned ha x2.2 with
        | none => simp [h4] at hy₂
        | some x4 =>
          simp only [h3, h4, Option.bind_some] at hy₁ hy₂
          split_ifs at hy₁ hy₂ with e1 e2
          · have hx3 : x3.2 = [] := List.eq_nil_of_length_eq_zero e1
            have hx4 : x4.2 = [] := List.eq_nil_of_length_eq_zero e2
            rcases hpq with ⟨u, hu⟩
            subst hu
            rw [splitSigned_append_right ha h1] at h2
            simp only [Option.some.injEq] at h2
            rw [← h2, splitSigned_append_right ha h3] at h4
            simp only [Option.some.injEq] at h4
            have hu0 : u = [] := by
              have := congrArg Prod.snd h4; simp [hx3, hx4] at this; exact this
            simp [hu0]
          · cases hy₂
          · cases hy₁
          · cases hy₁

private lemma encTruncMach_partrec {a : ℕ} (ha : 2 ≤ a) :
    Partrec (encTruncMach ha) :=
  Computable.ofOption (primrec_option_bind' (primrec_splitSigned ha)
    (primrec_option_bind' ((primrec_splitSigned ha).comp (Primrec.snd.comp Primrec.snd))
      (Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const 0))
        (Primrec.option_some.comp (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
        (Primrec.const none)))).to_comp |>.of_eq fun p => by
    rfl

private lemma kolmTrunc_upper_of_optimal {a b : ℕ} (ha : 2 ≤ a) (_hb : 2 ≤ b) {A : Set ℕ}
    {U : List (Fin a) →. (Bool × ℕ) × (Bool × ℕ)}
    (hU : IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : ℝ × ℝ),
      kolmTrunc a b U r x ≤
        ((encSigned ha (intToSigned ⌊(b : ℝ) ^ r * x.1⌋)).length +
          (encSigned ha (intToSigned ⌊(b : ℝ) ^ r * x.2⌋)).length + c : ℕ) := by
  have hrec : RecursiveIn (oracleSet A) (encTruncMach ha) :=
    (encTruncMach_partrec ha).recursiveIn
  have hopt : ∃ c : ℕ, ∀ (p : List (Fin a)) (y : (Bool × ℕ) × (Bool × ℕ)),
      y ∈ encTruncMach ha p → ∃ q, y ∈ U q ∧ q.length ≤ p.length + c := by
    rcases hU with ⟨_, ho⟩ | ⟨_, _, ho⟩
    · exact ho _ hrec
    · exact ho _ hrec (encTruncMach_prefixFree ha)
  obtain ⟨c, hc⟩ := hopt
  refine ⟨c, fun r x => ?_⟩
  let s₁ := intToSigned ⌊(b : ℝ) ^ r * x.1⌋
  let s₂ := intToSigned ⌊(b : ℝ) ^ r * x.2⌋
  let p := encSigned ha s₁ ++ encSigned ha s₂
  have hmp : (s₁, s₂) ∈ encTruncMach ha p := by
    simp only [encTruncMach, Part.mem_ofOption, p, splitSigned_append, Option.bind_some]
    rw [show encSigned ha s₂ = encSigned ha s₂ ++ [] by simp, splitSigned_append]
    simp
  obtain ⟨q, hq, hql⟩ := hc p (s₁, s₂) hmp
  exact le_trans (sInf_le ⟨q, hq, rfl⟩) (by
    exact_mod_cast (by simpa [p, List.length_append] using hql : q.length ≤ _))

private def encBallMach {a b : ℕ} (ha : 2 ≤ a) :
    List (Fin a) →. RatCode × RatCode := fun p =>
  Part.ofOption ((splitSelfDelimNat ha p).bind fun ⟨r', r0⟩ =>
    (splitSigned ha r0).bind fun ⟨s₁, r1⟩ =>
      (splitSigned ha r1).bind fun ⟨s₂, r2⟩ =>
        if r2.length = 0 then some ((s₁, b ^ r' - 1), (s₂, b ^ r' - 1)) else none)

private lemma encBallMach_prefixFree {a b : ℕ} (ha : 2 ≤ a) :
    IsPrefixFree a (encBallMach (b := b) ha) := by
  intro p q hp hq hpq
  obtain ⟨y₁, hy₁⟩ := Part.dom_iff_mem.1 hp
  obtain ⟨y₂, hy₂⟩ := Part.dom_iff_mem.1 hq
  simp only [encBallMach, Part.mem_ofOption] at hy₁ hy₂
  cases h0 : splitSelfDelimNat ha p with
  | none => simp [h0] at hy₁
  | some z1 =>
    cases h0' : splitSelfDelimNat ha q with
    | none => simp [h0'] at hy₂
    | some z2 =>
      simp only [h0, h0', Option.bind_some] at hy₁ hy₂
      have ⟨hr, ht0⟩ := splitSelfDelimNat_prefix_unique ha h0 h0' hpq
      have hdom1 : (encTruncMach ha z1.2).Dom := by
        cases h1 : splitSigned ha z1.2 with
        | none => simp [h1] at hy₁
        | some x1 =>
          simp only [h1, Option.bind_some] at hy₁
          cases h2 : splitSigned ha x1.2 with
          | none => simp [h2] at hy₁
          | some x2 =>
            simp only [h2, Option.bind_some] at hy₁
            split_ifs at hy₁ with e1
            · exact Part.dom_iff_mem.2 ⟨(x1.1, x2.1), by
                dsimp only [encTruncMach]
                rw [Part.mem_ofOption, h1, Option.bind_some, h2, Option.bind_some, if_pos e1]
                rfl⟩
            · cases hy₁
      have hdom2 : (encTruncMach ha z2.2).Dom := by
        cases h1 : splitSigned ha z2.2 with
        | none => simp [h1] at hy₂
        | some x1 =>
          simp only [h1, Option.bind_some] at hy₂
          cases h2 : splitSigned ha x1.2 with
          | none => simp [h2] at hy₂
          | some x2 =>
            simp only [h2, Option.bind_some] at hy₂
            split_ifs at hy₂ with e2
            · exact Part.dom_iff_mem.2 ⟨(x1.1, x2.1), by
                dsimp only [encTruncMach]
                rw [Part.mem_ofOption, h1, Option.bind_some, h2, Option.bind_some, if_pos e2]
                rfl⟩
            · cases hy₂
      have hz_eq : z1.2 = z2.2 := encTruncMach_prefixFree ha z1.2 z2.2 hdom1 hdom2 ht0
      rcases hpq with ⟨u, hu⟩
      subst hu
      rw [splitSelfDelimNat_append_right ha h0] at h0'
      have heq : z1.2 ++ u = z2.2 := congrArg Prod.snd (Option.some.inj h0')
      rw [hz_eq] at heq
      have hu0 : u = [] := by
        have := congrArg List.length heq; simp at this; exact this
      simp [hu0]

private lemma encBallMach_partrec {a b : ℕ} (ha : 2 ≤ a) :
    Partrec (encBallMach (b := b) ha) :=
  Computable.ofOption (primrec_option_bind' (primrec_splitSelfDelimNat ha)
    (primrec_option_bind' ((primrec_splitSigned ha).comp (Primrec.snd.comp Primrec.snd))
      (primrec_option_bind' ((primrec_splitSigned ha).comp (Primrec.snd.comp Primrec.snd))
        (Primrec.ite
          (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const 0))
          (Primrec.option_some.comp (Primrec.pair
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.nat_sub.comp (primrec_pow.comp (Primrec.const b)
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
                (Primrec.const 1)))
            (Primrec.pair (Primrec.fst.comp Primrec.snd)
              (Primrec.nat_sub.comp (primrec_pow.comp (Primrec.const b)
                (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
                (Primrec.const 1)))))
          (Primrec.const none))))).to_comp |>.of_eq fun p => by
    rfl

private lemma signedToReal_intToSigned (z : ℤ) :
    signedToReal (intToSigned z) = (z : ℝ) := by
  unfold signedToReal intToSigned
  by_cases h : z < 0
  · rw [if_pos h, if_pos rfl]
    have habs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos h.le
    have : ((z.natAbs : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := congrArg Int.cast habs
    simp only [Int.cast_natCast, Int.cast_neg] at this
    linarith
  · rw [if_neg h, if_neg Bool.false_ne_true]
    have hnn : 0 ≤ z := not_lt.1 h
    have habs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hnn
    have : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := congrArg Int.cast habs
    simpa only [Int.cast_natCast] using this

private lemma kolmBall_upper_of_optimal {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {A : Set ℕ}
    {U : List (Fin a) →. RatCode × RatCode}
    (hU : IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) :
    ∃ c : ℕ, ∀ (r : ℕ) (x : ℝ × ℝ),
      kolmBall a b U r x ≤
        ((selfDelimNat ha (r + 1)).length +
          (encSigned ha (intToSigned ⌊(b : ℝ) ^ (r + 1) * x.1⌋)).length +
          (encSigned ha (intToSigned ⌊(b : ℝ) ^ (r + 1) * x.2⌋)).length + c : ℕ) := by
  have hrec : RecursiveIn (oracleSet A) (encBallMach (b := b) ha) :=
    (encBallMach_partrec ha).recursiveIn
  have hopt : ∃ c : ℕ, ∀ (p : List (Fin a)) (y : RatCode × RatCode),
      y ∈ encBallMach (b := b) ha p → ∃ q, y ∈ U q ∧ q.length ≤ p.length + c := by
    rcases hU with ⟨_, ho⟩ | ⟨_, _, ho⟩
    · exact ho _ hrec
    · exact ho _ hrec (encBallMach_prefixFree ha)
  obtain ⟨c, hc⟩ := hopt
  refine ⟨c, fun r x => ?_⟩
  let r' := r + 1
  let z₁ : ℤ := ⌊(b : ℝ) ^ r' * x.1⌋
  let z₂ : ℤ := ⌊(b : ℝ) ^ r' * x.2⌋
  let q : RatCode × RatCode := ((intToSigned z₁, b ^ r' - 1), (intToSigned z₂, b ^ r' - 1))
  let p := selfDelimNat ha r' ++ encSigned ha (intToSigned z₁) ++ encSigned ha (intToSigned z₂)
  have hmp : q ∈ encBallMach (b := b) ha p := by
    simp only [encBallMach, Part.mem_ofOption, p, List.append_assoc, splitSelfDelimNat_append,
      Option.bind_some, splitSigned_append]
    rw [show encSigned ha (intToSigned z₂) = encSigned ha (intToSigned z₂) ++ [] by simp,
      splitSigned_append]
    simp [q]
  obtain ⟨w, hw, hwl⟩ := hc p q hmp
  have hbp : (0 : ℝ) < (b : ℝ) ^ r' := by positivity
  have hden : ((b ^ r' - 1 : ℕ) : ℝ) + 1 = (b : ℝ) ^ r' := by
    have h1 : 1 ≤ b ^ r' := Nat.one_le_pow r' b (by omega)
    have : b ^ r' - 1 + 1 = b ^ r' := Nat.sub_add_cancel h1
    exact_mod_cast this
  have hdist1 : |ratCodeToReal q.1 - x.1| ≤ ((b : ℝ) ^ r')⁻¹ := by
    simp only [q, ratCodeToReal, signedToReal_intToSigned, hden]
    have hf1 : (z₁ : ℝ) ≤ (b : ℝ) ^ r' * x.1 := Int.floor_le _
    have hf2 : (b : ℝ) ^ r' * x.1 - 1 < (z₁ : ℝ) := Int.sub_one_lt_floor _
    rw [abs_le]
    constructor
    · have : -1 ≤ (z₁ : ℝ) - (b : ℝ) ^ r' * x.1 := by linarith
      have hd := div_le_div_of_nonneg_right this hbp.le
      field_simp [hbp.ne'] at hd ⊢; linarith
    · have : (z₁ : ℝ) - (b : ℝ) ^ r' * x.1 ≤ 1 := by linarith
      have hd := div_le_div_of_nonneg_right this hbp.le
      field_simp [hbp.ne'] at hd ⊢; linarith
  have hdist2 : |ratCodeToReal q.2 - x.2| ≤ ((b : ℝ) ^ r')⁻¹ := by
    simp only [q, ratCodeToReal, signedToReal_intToSigned, hden]
    have hf1 : (z₂ : ℝ) ≤ (b : ℝ) ^ r' * x.2 := Int.floor_le _
    have hf2 : (b : ℝ) ^ r' * x.2 - 1 < (z₂ : ℝ) := Int.sub_one_lt_floor _
    rw [abs_le]
    constructor
    · have : -1 ≤ (z₂ : ℝ) - (b : ℝ) ^ r' * x.2 := by linarith
      have hd := div_le_div_of_nonneg_right this hbp.le
      field_simp [hbp.ne'] at hd ⊢; linarith
    · have : (z₂ : ℝ) - (b : ℝ) ^ r' * x.2 ≤ 1 := by linarith
      have hd := div_le_div_of_nonneg_right this hbp.le
      field_simp [hbp.ne'] at hd ⊢; linarith
  have hball : (ratCodeToReal q.1 - x.1) ^ 2 + (ratCodeToReal q.2 - x.2) ^ 2 ≤
      ((b : ℝ) ^ r)⁻¹ ^ 2 := by
    have hsq1 : (ratCodeToReal q.1 - x.1) ^ 2 ≤ ((b : ℝ) ^ r')⁻¹ ^ 2 := by
      nlinarith [abs_nonneg (ratCodeToReal q.1 - x.1), sq_abs (ratCodeToReal q.1 - x.1)]
    have hsq2 : (ratCodeToReal q.2 - x.2) ^ 2 ≤ ((b : ℝ) ^ r')⁻¹ ^ 2 := by
      nlinarith [abs_nonneg (ratCodeToReal q.2 - x.2), sq_abs (ratCodeToReal q.2 - x.2)]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    have hbr_pos : (0 : ℝ) < (b : ℝ) ^ r := by positivity
    calc (ratCodeToReal q.1 - x.1) ^ 2 + (ratCodeToReal q.2 - x.2) ^ 2
        ≤ 2 * ((b : ℝ) ^ r')⁻¹ ^ 2 := by linarith
      _ ≤ ((b : ℝ) ^ 2) * ((b : ℝ) ^ r')⁻¹ ^ 2 := by
          exact mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = ((b : ℝ) ^ r)⁻¹ ^ 2 := by
          simp only [r', pow_succ]; field_simp [hbr_pos.ne', (show (b : ℝ) ≠ 0 by positivity)]
  have hkb : kolmBall a b U r x ≤ kolm a U q := sInf_le ⟨q, hball, rfl⟩
  have hkq : kolm a U q ≤ (w.length : ℕ∞) := sInf_le ⟨w, hw, rfl⟩
  refine (hkb.trans hkq).trans ?_
  have hle : w.length ≤ (selfDelimNat ha r').length + (encSigned ha (intToSigned z₁)).length +
      (encSigned ha (intToSigned z₂)).length + c := by
    simpa [p, List.length_append, add_assoc] using hwl
  exact Nat.cast_le.2 hle

-- 3. Universal counting bound for any machine `U : List (Fin a) →. α`

private lemma exists_finset_kolm_lt {α : Type*} [DecidableEq α] {a : ℕ} (ha : 2 ≤ a)
    (U : List (Fin a) →. α) (m : ℕ) :
    ∃ S : Finset α, S.card ≤ a ^ m ∧ ∀ y : α, kolm a U y < (m : ℕ∞) → y ∈ S := by
  classical
  let allW : Finset (Σ l : Fin m, Fin l.1 → Fin a) := Finset.univ
  let toList : (Σ l : Fin m, Fin l.1 → Fin a) → List (Fin a) :=
    fun ⟨_, f⟩ => List.ofFn f
  let S : Finset α := allW.biUnion fun w =>
    if h : (U (toList w)).Dom then {(U (toList w)).get h} else ∅
  refine ⟨S, ?_, ?_⟩
  · have h1 : S.card ≤ allW.card := by
      calc S.card ≤ ∑ w ∈ allW, (if h : (U (toList w)).Dom then
              ({(U (toList w)).get h} : Finset α) else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ allW, 1 := Finset.sum_le_sum fun w _ => by split_ifs <;> simp
        _ = allW.card := by simp
    have h2 : allW.card = ∑ l : Fin m, a ^ l.1 := by
      simp [allW, Fintype.card_sigma, Fintype.card_fin]
    have h3 : ∑ l : Fin m, a ^ l.1 ≤ a ^ m := by
      clear * - ha
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
        nlinarith [Nat.one_le_pow k a (by omega)]
    exact h1.trans (h2.symm ▸ h3)
  · intro y hy
    unfold kolm at hy
    rw [sInf_lt_iff] at hy
    rcases hy with ⟨k, ⟨p, hp, rfl⟩, hkm⟩
    have hlt : p.length < m := by exact_mod_cast hkm
    let w : Σ l : Fin m, Fin l.1 → Fin a := ⟨⟨p.length, hlt⟩, fun i => p.get i⟩
    have hwl : toList w = p := by
      simp only [toList, w]
      exact List.ofFn_get p
    refine Finset.mem_biUnion.2 ⟨w, Finset.mem_univ w, ?_⟩
    have hp' : y ∈ U (toList w) := hwl.symm ▸ hp
    have hdom : (U (toList w)).Dom := Part.dom_iff_mem.2 ⟨y, hp'⟩
    rw [dif_pos hdom, Finset.mem_singleton]
    exact Part.mem_unique hp' (Part.get_mem hdom)

-- 4. 1D Gaussian interval bound and k-fold Brownian motion hitting probability

private noncomputable def phi (δ u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else min 1 (δ / u)

private lemma phi_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) : 0 ≤ phi δ u := by
  unfold phi
  split_ifs with h
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg hδ (lt_of_not_ge h).le)

private lemma phi_le_one (δ u : ℝ) : phi δ u ≤ 1 := by
  unfold phi
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma measurable_phi (δ : ℝ) : Measurable (phi δ) := by
  unfold phi
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.min (measurable_const.div measurable_id))

private lemma gaussianReal_Icc_le (μ : ℝ) (v : ℝ≥0) (x ε : ℝ) (hε : 0 ≤ ε) :
    gaussianReal μ v (Set.Icc x (x + ε)) ≤
      ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v : ℝ))) := by
  by_cases hv : v = 0
  · subst hv
    simp only [NNReal.coe_zero, phi, le_refl, ↓reduceIte, Real.sqrt_one, ENNReal.ofReal_one]
    exact prob_le_one
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hle1 : gaussianReal μ v (Set.Icc x (x + ε)) ≤ 1 := prob_le_one
    have hpdf : ∀ y : ℝ, gaussianPDF μ v y ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      intro y
      rw [gaussianPDF, gaussianPDFReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        rw [neg_div, neg_nonpos]; positivity
      calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ)))
          ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _
    have hle2 : gaussianReal μ v (Set.Icc x (x + ε)) ≤
        ENNReal.ofReal (ε / Real.sqrt (2 * Real.pi * v)) := by
      rw [gaussianReal_apply μ hv (Set.Icc x (x + ε))]
      calc ∫⁻ y in Set.Icc x (x + ε), gaussianPDF μ v y
          ≤ ∫⁻ _y in Set.Icc x (x + ε),
              ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ :=
            setLIntegral_mono' measurableSet_Icc fun y _ => hpdf y
        _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ * volume (Set.Icc x (x + ε)) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ * ENNReal.ofReal ε := by
            rw [Real.volume_Icc, add_sub_cancel_left]
        _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * ε) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (ε / Real.sqrt (2 * Real.pi * v)) := by ring_nf
    have hsq : Real.sqrt (ε ^ 2 / (2 * Real.pi) / (v : ℝ)) =
        ε / Real.sqrt (2 * Real.pi * v) := by
      rw [div_div, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε]
    unfold phi
    rw [if_neg (not_le.2 hv_pos)]
    by_cases hm : 1 ≤ ε ^ 2 / (2 * Real.pi) / (v : ℝ)
    · rw [min_eq_left hm, Real.sqrt_one, ENNReal.ofReal_one]; exact hle1
    · rw [min_eq_right (le_of_not_ge hm), hsq]; exact hle2

private lemma pi_gaussian_partialSums_le (k : ℕ) (v : Fin k → ℝ≥0) (a ε : ℝ) (hε : 0 ≤ ε)
    (s0 : ℝ) :
    Measure.pi (fun i : Fin k => gaussianReal 0 (v i))
      {x : Fin k → ℝ | ∀ i : Fin k,
        s0 + ∑ j : Fin k with j ≤ i, x j ∈ Set.Icc a (a + ε)} ≤
      ∏ i : Fin k, ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i : ℝ))) := by
  induction k generalizing s0 with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact prob_le_one
  | succ k ih =>
    let μ0 : Measure ℝ := gaussianReal 0 (v 0)
    let μr : Measure (Fin k → ℝ) := Measure.pi fun i : Fin k => gaussianReal 0 (v i.succ)
    have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) => gaussianReal 0 (v i)) 0
    let S : Set (Fin (k + 1) → ℝ) :=
      {x | ∀ i : Fin (k + 1), s0 + ∑ j : Fin (k + 1) with j ≤ i, x j ∈ Set.Icc a (a + ε)}
    have hS_meas : MeasurableSet S := by
      have hSeq : S = ⋂ i : Fin (k + 1),
          {x : Fin (k + 1) → ℝ | s0 + ∑ j : Fin (k + 1) with j ≤ i, x j ∈ Set.Icc a (a + ε)} := by
        ext x; simp [S]
      rw [hSeq]
      exact MeasurableSet.iInter fun i =>
        (measurable_const.add (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
          measurableSet_Icc
    let T : Set (ℝ × (Fin k → ℝ)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm ⁻¹' S
    have hT_meas : MeasurableSet T :=
      (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable hS_meas
    have hmeas_eq : Measure.pi (fun i : Fin (k + 1) => gaussianReal 0 (v i)) S =
        (μ0.prod μr) T := by
      have hmap := hmp.map_eq
      have hpre : S = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) ⁻¹' T := by
        ext x; simp [T]
      rw [hpre, ← Measure.map_apply (MeasurableEquiv.piFinSuccAbove _ 0).measurable hT_meas, hmap]
      simp only [μ0, μr, Fin.succAbove_zero]
    rw [hmeas_eq, Measure.prod_apply hT_meas, Fin.prod_univ_succ]
    have hslice : ∀ y : ℝ, μr (Prod.mk y ⁻¹' T) ≤
        Set.indicator (Set.Icc (a - s0) (a - s0 + ε))
          (fun _ => ∏ i : Fin k,
            ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i.succ : ℝ)))) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (a - s0) (a - s0 + ε)
      · rw [Set.indicator_of_mem hy]
        have hsub : Prod.mk y ⁻¹' T ⊆
            {z : Fin k → ℝ | ∀ i : Fin k,
              (s0 + y) + ∑ j : Fin k with j ≤ i, z j ∈ Set.Icc a (a + ε)} := by
          intro z hz i
          have hi := hz i.succ
          have hsum : ∑ j : Fin (k + 1) with j ≤ i.succ,
              (Fin.cons y z : Fin (k + 1) → ℝ) j =
              y + ∑ j : Fin k with j ≤ i, z j := by
            have h0 : (0 : Fin (k + 1)) ≤ i.succ := Fin.zero_le _
            simp only [Finset.sum_filter, Fin.sum_univ_succ, h0, ↓reduceIte, Fin.cons_zero,
              Fin.cons_succ]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.succ_le_succ_iff]
          simpa [T, MeasurableEquiv.piFinSuccAbove_symm_apply, hsum, add_assoc] using hi
        exact (measure_mono hsub).trans (ih (fun i => v i.succ) (s0 + y))
      · rw [Set.indicator_of_notMem hy]
        have hemp : Prod.mk y ⁻¹' T = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hz
          have h0 := hz 0
          have hsum0 : ∑ j : Fin (k + 1) with j ≤ 0,
              (Fin.cons y z : Fin (k + 1) → ℝ) j = y := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j hj hne
              exfalso; exact hne (Fin.le_zero_iff.1 (Finset.mem_filter.1 hj).2)
            · simp
          have hcons : ∀ j : Fin (k + 1),
              (Fin.insertNthEquiv (fun _ : Fin (k + 1) => ℝ) 0) (y, z) j =
                (Fin.cons y z : Fin (k + 1) → ℝ) j := fun j => by
            cases j using Fin.cases with
            | zero => simp
            | succ i => simp
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, hcons, hsum0] at h0
          exact hy ⟨by linarith [h0.1], by linarith [h0.2]⟩
        rw [hemp, measure_empty]
    calc ∫⁻ y, μr (Prod.mk y ⁻¹' T) ∂μ0
        ≤ ∫⁻ y, Set.indicator (Set.Icc (a - s0) (a - s0 + ε))
            (fun _ => ∏ i : Fin k,
              ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i.succ : ℝ)))) y ∂μ0 :=
          lintegral_mono hslice
      _ = (∏ i : Fin k,
            ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i.succ : ℝ)))) *
            μ0 (Set.Icc (a - s0) (a - s0 + ε)) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = μ0 (Set.Icc (a - s0) (a - s0 + ε)) *
            ∏ i : Fin k,
              ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i.succ : ℝ))) :=
          mul_comm _ _
      _ ≤ ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v 0 : ℝ))) *
            ∏ i : Fin k,
              ENNReal.ofReal (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) (v i.succ : ℝ))) :=
          mul_le_mul' (gaussianReal_Icc_le 0 (v 0) (a - s0) ε hε) le_rfl

private lemma brownian1D_finite_Icc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (k : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (a ε : ℝ) (hε : 0 ≤ ε) :
    P {ω | ∀ i : Fin k, X (t i.succ) ω ∈ Set.Icc a (a + ε)} ≤
      ∏ i : Fin k, ENNReal.ofReal
        (Real.sqrt (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ)))) := by
  let inc : Fin k → Ω → ℝ := fun i ω => X (t i.succ) ω - X (t i.castSucc) ω
  have hind : iIndepFun inc P := hX.toIsPreBrownianReal.hasIndepIncrements k t ht
  have hlaw : ∀ i : Fin k,
      P.map (inc i) = gaussianReal 0 (nndist (t i.succ).1 (t i.castSucc).1) :=
    fun i => (hX.toIsPreBrownianReal.hasLaw_sub (t i.succ) (t i.castSucc)).map_eq
  have hae_m : ∀ i : Fin k, AEMeasurable (inc i) P :=
    fun i => (hX.toIsPreBrownianReal.aemeasurable _).sub (hX.toIsPreBrownianReal.aemeasurable _)
  have hmap : P.map (fun ω i => inc i ω) =
      Measure.pi fun i : Fin k => gaussianReal 0 (nndist (t i.succ).1 (t i.castSucc).1) := by
    rw [hind.map_fun_eq_pi_map hae_m]
    congr 1; funext i; exact hlaw i
  let S : Set (Fin k → ℝ) :=
    {x | ∀ i : Fin k, 0 + ∑ j : Fin k with j ≤ i, x j ∈ Set.Icc a (a + ε)}
  have hS_meas : MeasurableSet S := by
    have hSeq : S = ⋂ i : Fin k,
        {x : Fin k → ℝ | 0 + ∑ j : Fin k with j ≤ i, x j ∈ Set.Icc a (a + ε)} := by
      ext x; simp [S]
    rw [hSeq]
    exact MeasurableSet.iInter fun i =>
      (measurable_const.add (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
        measurableSet_Icc
  have htele : ∀ (ω : Ω) (i : Fin k),
      ∑ j : Fin k with j ≤ i, inc j ω = X (t i.succ) ω - X 0 ω := by
    intro ω i
    rcases i with ⟨m, hm⟩
    induction m with
    | zero =>
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [inc, ht0]
      · intro j hj hne
        exfalso; apply hne; ext
        have : j.1 ≤ 0 := Fin.le_iff_val_le_val.1 (Finset.mem_filter.1 hj).2
        change j.1 = 0; omega
      · simp
    | succ m ihm =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hsplit : Finset.univ.filter (fun j : Fin k => j ≤ ⟨m + 1, hm⟩) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin k => j ≤ ⟨m, hm'⟩)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      have hnm : (⟨m + 1, hm⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k => j ≤ ⟨m, hm'⟩) := by
        simp [Fin.le_iff_val_le_val]
      rw [hsplit, Finset.sum_insert hnm, ihm hm']
      simp [inc]
  have hle_pre : P {ω | ∀ i : Fin k, X (t i.succ) ω ∈ Set.Icc a (a + ε)} ≤
      P ((fun ω i => inc i ω) ⁻¹' S) := by
    refine measure_mono_ae ?_
    filter_upwards [hX.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0 hmem i
    simp only [zero_add, htele ω i, h0, sub_zero]
    exact hmem i
  have hpre_eq : P ((fun ω i => inc i ω) ⁻¹' S) =
      Measure.pi (fun i : Fin k => gaussianReal 0 (nndist (t i.succ).1 (t i.castSucc).1)) S := by
    rw [← hmap, Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ hae_m) hS_meas]
  have hle_pi := pi_gaussian_partialSums_le k
    (fun i => nndist (t i.succ).1 (t i.castSucc).1) a ε hε 0
  refine (hle_pre.trans (hpre_eq.le.trans hle_pi)).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have hle_t : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) := ht (Fin.castSucc_le_succ i)
  have hnd : (nndist (t i.succ).1 (t i.castSucc).1 : ℝ) = (t i.succ : ℝ) - (t i.castSucc : ℝ) := by
    rw [coe_nndist, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 hle_t)
  rw [hnd]

private lemma brownian2D_finite_square_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ × ℝ} (hB : IsBrownian2D B P) (k : ℕ) (t : Fin (k + 1) → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (a₁ a₂ ε : ℝ) (hε : 0 ≤ ε) :
    P {ω | ∀ i : Fin k, (B (t i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
        (B (t i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} ≤
      ∏ i : Fin k, ENNReal.ofReal
        (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ))) := by
  let I : Finset ℝ≥0 := Finset.univ.image (fun i : Fin k => t i.succ)
  let g₁ : (I → ℝ) → (Fin k → ℝ) := fun f i =>
    f ⟨t i.succ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let g₂ : (I → ℝ) → (Fin k → ℝ) := g₁
  have hg : Measurable g₁ := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hind : IndepFun (fun ω (i : Fin k) => (B (t i.succ) ω).1)
      (fun ω (i : Fin k) => (B (t i.succ) ω).2) P :=
    (hB.2.2 I).comp hg hg
  let A₁ : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc a₁ (a₁ + ε)
  let A₂ : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc a₂ (a₂ + ε)
  have hA₁ : MeasurableSet A₁ := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hA₂ : MeasurableSet A₂ := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hfac := hind.measure_inter_preimage_eq_mul A₁ A₂ hA₁ hA₂
  have hset : {ω | ∀ i : Fin k, (B (t i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
        (B (t i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} =
      ((fun ω i => (B (t i.succ) ω).1) ⁻¹' A₁) ∩
        ((fun ω i => (B (t i.succ) ω).2) ⁻¹' A₂) := by
    ext ω
    simp only [A₁, A₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_ofPred_eq, forall_and]
  rw [hset, hfac]
  have h1 := brownian1D_finite_Icc_le hB.1 k t ht ht0 a₁ ε hε
  have h2 := brownian1D_finite_Icc_le hB.2.1 k t ht ht0 a₂ ε hε
  calc P ((fun ω i => (B (t i.succ) ω).1) ⁻¹' A₁) *
          P ((fun ω i => (B (t i.succ) ω).2) ⁻¹' A₂)
      ≤ (∏ i : Fin k, ENNReal.ofReal (Real.sqrt
            (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ))))) *
          (∏ i : Fin k, ENNReal.ofReal (Real.sqrt
            (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ))))) :=
        mul_le_mul'
          (by
            have : (fun ω (i : Fin k) => (B (t i.succ) ω).1) ⁻¹' A₁ =
                {ω | ∀ i : Fin k, (B (t i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε)} := by
              ext ω; exact Set.mem_univ_pi
            rw [this]; exact h1)
          (by
            have : (fun ω (i : Fin k) => (B (t i.succ) ω).2) ⁻¹' A₂ =
                {ω | ∀ i : Fin k, (B (t i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} := by
              ext ω; exact Set.mem_univ_pi
            rw [this]; exact h2)
    _ = ∏ i : Fin k,
          (ENNReal.ofReal (Real.sqrt
            (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ)))) *
          ENNReal.ofReal (Real.sqrt
            (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ))))) := by
        rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin k, ENNReal.ofReal
          (phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hnn : 0 ≤ phi (ε ^ 2 / (2 * Real.pi)) ((t i.succ : ℝ) - (t i.castSucc : ℝ)) :=
          phi_nonneg (by positivity) _
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hnn]

-- 5. Simplex integral, k-th occupation-time moment, and uniform dyadic Borel-Cantelli

private lemma lintegral_phi_Icc_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (phi δ u) ≤
      ENNReal.ofReal (δ * (1 - Real.log δ)) := by
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 δ ∪ Set.Ioc δ 1 := by
    intro u ⟨hu0, hu1⟩
    by_cases h : u ≤ δ
    · exact Or.inl ⟨hu0, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hu1⟩
  have h1 : ∫⁻ u in Set.Icc (0 : ℝ) δ, ENNReal.ofReal (phi δ u) ≤ ENNReal.ofReal δ := by
    calc ∫⁻ u in Set.Icc (0 : ℝ) δ, ENNReal.ofReal (phi δ u)
        ≤ ∫⁻ _u in Set.Icc (0 : ℝ) δ, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Icc fun u _ =>
            ENNReal.ofReal_le_one.2 (phi_le_one δ u)
      _ = volume (Set.Icc (0 : ℝ) δ) := by simp
      _ = ENNReal.ofReal δ := by rw [Real.volume_Icc, sub_zero]
  have h2 : ∫⁻ u in Set.Ioc δ 1, ENNReal.ofReal (phi δ u) ≤
      ENNReal.ofReal (-(δ * Real.log δ)) := by
    have heq : ∀ u ∈ Set.Ioc δ 1, ENNReal.ofReal (phi δ u) = ENNReal.ofReal (δ * u⁻¹) := by
      intro u ⟨hud, _⟩
      have hu0 : 0 < u := hδ0.trans hud
      unfold phi
      rw [if_neg (not_le.2 hu0), min_eq_right ((div_le_one hu0).2 hud.le), div_eq_mul_inv]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq]
    have hint : IntervalIntegrable (fun u : ℝ => δ * u⁻¹) volume δ 1 := by
      refine (intervalIntegral.intervalIntegrable_inv ?_ (by fun_prop)).const_mul δ
      intro u hu
      rw [Set.uIcc_of_le hδ1] at hu
      exact (hδ0.trans_le hu.1).ne'
    have hnn : ∀ u ∈ Set.Ioc δ 1, 0 ≤ δ * u⁻¹ := fun u ⟨hud, _⟩ => by
      have : 0 < u := hδ0.trans hud; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    rw [← intervalIntegral.integral_of_le hδ1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hδ0 zero_lt_one, one_div, Real.log_inv]
    ring_nf; exact le_rfl
  calc ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (phi δ u)
      ≤ ∫⁻ u in Set.Icc 0 δ ∪ Set.Ioc δ 1, ENNReal.ofReal (phi δ u) :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ u in Set.Icc 0 δ, ENNReal.ofReal (phi δ u)) +
          ∫⁻ u in Set.Ioc δ 1, ENNReal.ofReal (phi δ u) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (-(δ * Real.log δ)) := add_le_add h1 h2
    _ = ENNReal.ofReal (δ * (1 - Real.log δ)) := by
        rw [← ENNReal.ofReal_add hδ0.le]
        · ring_nf
        · have : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
          nlinarith

private noncomputable def unitLeb : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma simplex_phi_prod_le (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ t : Fin k → ℝ,
      Set.indicator {t : Fin k → ℝ | Monotone t}
        (fun t => ∏ i : Fin k, ENNReal.ofReal (phi δ
          (t i - if _h : i.1 = 0 then (0 : ℝ) else t ⟨i.1 - 1, by omega⟩))) t
      ∂(Measure.pi fun _ : Fin k => unitLeb) ≤
      (ENNReal.ofReal (δ * (1 - Real.log δ))) ^ k := by
  let M : ℝ≥0∞ := ENNReal.ofReal (δ * (1 - Real.log δ))
  have h1d : ∀ c : ℝ, 0 ≤ c →
      ∫⁻ x in Set.Icc c 1, ENNReal.ofReal (phi δ (x - c)) ≤ M := by
    intro c hc
    by_cases hc1 : c ≤ 1
    · have himg : (fun u => u + c) '' Set.Icc 0 (1 - c) = Set.Icc c 1 := by
        ext x; simp only [Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · intro ⟨hcx, hx1⟩; exact ⟨x - c, ⟨by linarith, by linarith⟩, by ring⟩
      have hmp : MeasurePreserving (fun u : ℝ => u + c) volume volume :=
        measurePreserving_add_right volume c
      calc ∫⁻ x in Set.Icc c 1, ENNReal.ofReal (phi δ (x - c))
          = ∫⁻ x in (fun u => u + c) '' Set.Icc 0 (1 - c), ENNReal.ofReal (phi δ (x - c)) := by
              rw [himg]
        _ = ∫⁻ u in Set.Icc 0 (1 - c), ENNReal.ofReal (phi δ ((u + c) - c)) := by
              exact (hmp.setLIntegral_comp_emb (measurableEmbedding_addRight c) _ _).symm
        _ = ∫⁻ u in Set.Icc 0 (1 - c), ENNReal.ofReal (phi δ u) := by
              simp only [add_sub_cancel_right]
        _ ≤ ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (phi δ u) :=
              lintegral_mono_set (Set.Icc_subset_Icc_right (by linarith))
        _ ≤ M := lintegral_phi_Icc_le hδ0 hδ1
    · have hemp : Set.Icc c 1 = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hemp, setLIntegral_empty]; exact bot_le
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    calc ∫⁻ t : Fin 0 → ℝ, Set.indicator {t | Monotone t} (fun _ => (1 : ℝ≥0∞)) t
            ∂(Measure.pi fun _ : Fin 0 => unitLeb)
        ≤ ∫⁻ _t : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 => unitLeb) :=
          lintegral_mono fun t => Set.indicator_le_self _ _ t
      _ = (Measure.pi fun _ : Fin 0 => unitLeb) Set.univ := by simp
      _ = 1 := by simp [unitLeb]
  | succ k ih =>
    have _ : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩
    have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin k => unitLeb) :=
      Measure.pi.instIsProbabilityMeasure _
    let νk := Measure.pi fun _ : Fin k => unitLeb
    let f : (Fin (k + 1) → ℝ) → ℝ≥0∞ := Set.indicator {t | Monotone t}
      (fun t => ∏ i : Fin (k + 1), ENNReal.ofReal (phi δ
        (t i - if h : i.1 = 0 then (0 : ℝ) else t ⟨i.1 - 1, by omega⟩)))
    have hmon_meas : MeasurableSet {t : Fin (k + 1) → ℝ | Monotone t} := by
      have : {t : Fin (k + 1) → ℝ | Monotone t} =
          ⋂ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≤ j), {t | t i ≤ t j} := by
        ext t; simp [Monotone]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ =>
          measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    have hf_meas : Measurable f := by
      refine Measurable.indicator ?_ hmon_meas
      refine Finset.measurable_prod _ fun i _ => ?_
      refine ENNReal.measurable_ofReal.comp ((measurable_phi δ).comp ?_)
      split_ifs
      · exact (measurable_pi_apply i).sub measurable_const
      · exact (measurable_pi_apply i).sub (measurable_pi_apply _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unitLeb) (Fin.last k)
    have hrew' : ∫⁻ t, f t ∂(Measure.pi fun _ : Fin (k + 1) => unitLeb) =
        ∫⁻ z : Fin k → ℝ, ∫⁻ x : ℝ, f (e.symm (x, z)) ∂unitLeb ∂νk := by
      rw [← lintegral_prod_symm (fun p => f (e.symm p))
        (hf_meas.comp e.symm.measurable).aemeasurable]
      rw [← hmp.map_eq]
      change _ = ∫⁻ z, (f ∘ e.symm) z ∂(Measure.map e _)
      rw [lintegral_map (hf_meas.comp e.symm.measurable) e.measurable]
      exact lintegral_congr fun t => congrArg f (e.symm_apply_apply t).symm
    rw [hrew', pow_succ]
    have hae_z : ∀ᵐ z ∂νk, ∀ i : Fin k, z i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hsub : {z : Fin k → ℝ | ¬ ∀ i : Fin k, z i ∈ Set.Icc (0 : ℝ) 1} ⊆
          (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) 1)ᶜ := by
        intro z hz hmem; exact hz fun i => hmem i (Set.mem_univ i)
      refine measure_mono_null hsub ?_
      rw [prob_compl_eq_zero_iff] -- wait `unitLeb` IS a probability measure!
      · dsimp only [νk]; rw [Measure.pi_pi]; simp [unitLeb]
      · exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hinner : ∀ z : Fin k → ℝ, (∀ i : Fin k, z i ∈ Set.Icc (0 : ℝ) 1) →
        ∫⁻ x : ℝ, f (e.symm (x, z)) ∂unitLeb ≤
          Set.indicator {z : Fin k → ℝ | Monotone z}
            (fun z => ∏ i : Fin k, ENNReal.ofReal (phi δ
              (z i - if h : i.1 = 0 then (0 : ℝ) else z ⟨i.1 - 1, by omega⟩))) z * M := by
      intro z hz
      let prevZ : ℝ := if h : k = 0 then 0 else z ⟨k - 1, by omega⟩
      have hprev_nn : 0 ≤ prevZ := by
        dsimp only [prevZ]; split_ifs with h
        · exact le_rfl
        · exact (hz _).1
      by_cases hmz : Monotone z
      · rw [Set.indicator_of_mem hmz]
        -- Cleanly use `setLIntegral_mono'` on `unitLeb = volume.restrict (Icc 0 1)`
        change ∫⁻ x in Set.Icc (0 : ℝ) 1, f (e.symm (x, z)) ≤ _
        calc ∫⁻ x in Set.Icc (0 : ℝ) 1, f (e.symm (x, z))
            ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1,
                (∏ i : Fin k, ENNReal.ofReal (phi δ
                  (z i - if h : i.1 = 0 then 0 else z ⟨i.1 - 1, by omega⟩))) *
                Set.indicator (Set.Icc prevZ 1)
                  (fun x => ENNReal.ofReal (phi δ (x - prevZ))) x := by
              refine setLIntegral_mono' measurableSet_Icc fun x ⟨hx0, hx1⟩ => ?_
              dsimp only [f]
              by_cases hmx : Monotone (e.symm (x, z))
              · rw [Set.indicator_of_mem hmx, Fin.prod_univ_castSucc]
                have he_cs : ∀ i : Fin k, e.symm (x, z) i.castSucc = z i := fun i => by
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
                have he_last : e.symm (x, z) (Fin.last k) = x := by
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
                have hprod_eq : ∏ i : Fin k, ENNReal.ofReal (phi δ
                    (e.symm (x, z) i.castSucc -
                      if h : i.castSucc.1 = 0 then 0
                      else e.symm (x, z) ⟨i.castSucc.1 - 1, by omega⟩)) =
                    ∏ i : Fin k, ENNReal.ofReal (phi δ
                      (z i - if h : i.1 = 0 then 0 else z ⟨i.1 - 1, by omega⟩)) := by
                  refine Finset.prod_congr rfl fun i _ => ?_
                  rw [he_cs i]
                  simp only [Fin.val_castSucc]
                  split_ifs with h
                  · rfl
                  · have : (⟨i.1 - 1, by omega⟩ : Fin (k + 1)) =
                        (⟨i.1 - 1, by omega⟩ : Fin k).castSucc := by ext; simp
                    rw [this, he_cs]
                have hpx : prevZ ≤ x := by
                  dsimp only [prevZ]; split_ifs with hk0
                  · exact hx0
                  · have := hmx (Fin.le_last (⟨k - 1, by omega⟩ : Fin k).castSucc)
                    rwa [he_cs, he_last] at this
                have hdiff : (if h : (Fin.last k).1 = 0 then (0 : ℝ)
                    else e.symm (x, z) ⟨(Fin.last k).1 - 1, by omega⟩) = prevZ := by
                  dsimp only [prevZ, Fin.val_last]
                  split_ifs with hk0
                  · rfl
                  · have : (⟨k - 1, by omega⟩ : Fin (k + 1)) =
                        (⟨k - 1, by omega⟩ : Fin k).castSucc := by ext; simp
                    rw [this, he_cs]
                rw [hprod_eq, he_last, hdiff,
                  Set.indicator_of_mem (show x ∈ Set.Icc prevZ 1 from ⟨hpx, hx1⟩)]
              · rw [Set.indicator_of_notMem hmx]; exact bot_le
          _ = (∏ i : Fin k, ENNReal.ofReal (phi δ
                (z i - if h : i.1 = 0 then 0 else z ⟨i.1 - 1, by omega⟩))) *
              ∫⁻ x in Set.Icc (0 : ℝ) 1,
                Set.indicator (Set.Icc prevZ 1)
                  (fun x => ENNReal.ofReal (phi δ (x - prevZ))) x :=
              lintegral_const_mul _ (Measurable.indicator
                (ENNReal.measurable_ofReal.comp ((measurable_phi δ).comp
                  (measurable_id.sub measurable_const))) measurableSet_Icc)
          _ ≤ (∏ i : Fin k, ENNReal.ofReal (phi δ
                (z i - if h : i.1 = 0 then 0 else z ⟨i.1 - 1, by omega⟩))) * M := by
              refine mul_le_mul' le_rfl ?_
              rw [lintegral_indicator measurableSet_Icc,
                Measure.restrict_restrict measurableSet_Icc]
              exact (lintegral_mono_set Set.inter_subset_left).trans (h1d prevZ hprev_nn)
      · rw [Set.indicator_of_notMem hmz, zero_mul]
        have hf0 : ∀ x : ℝ, f (e.symm (x, z)) = 0 := fun x => by
          apply Set.indicator_of_notMem
          intro hmx; apply hmz; intro i j hij
          have := hmx (Fin.castSucc_le_castSucc_iff.2 hij)
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
        simp [hf0]
    have _ : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩
    calc ∫⁻ z : Fin k → ℝ, ∫⁻ x : ℝ, f (e.symm (x, z)) ∂unitLeb ∂νk
        ≤ ∫⁻ z : Fin k → ℝ,
            Set.indicator {z | Monotone z}
              (fun z => ∏ i : Fin k, ENNReal.ofReal (phi δ
                (z i - if h : i.1 = 0 then (0 : ℝ) else z ⟨i.1 - 1, by omega⟩))) z * M ∂νk :=
          lintegral_mono_ae (hae_z.mono fun z hz => hinner z hz)
      _ = (∫⁻ z : Fin k → ℝ,
            Set.indicator {z | Monotone z}
              (fun z => ∏ i : Fin k, ENNReal.ofReal (phi δ
                (z i - if h : i.1 = 0 then (0 : ℝ) else z ⟨i.1 - 1, by omega⟩))) z ∂νk) * M := by
          rw [lintegral_mul_const]
          refine Measurable.indicator ?_ ?_
          · refine Finset.measurable_prod _ fun i _ =>
              ENNReal.measurable_ofReal.comp ((measurable_phi δ).comp ?_)
            split_ifs
            · exact (measurable_pi_apply i).sub measurable_const
            · exact (measurable_pi_apply i).sub (measurable_pi_apply _)
          · have : {z : Fin k → ℝ | Monotone z} =
                ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {z | z i ≤ z j} := by
              ext z; simp [Monotone]
            rw [this]
            exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
              MeasurableSet.iInter fun _ =>
                measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
      _ ≤ M ^ k * M := mul_le_mul' ih le_rfl

private lemma joint_aemeasurable_of_brownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    AEMeasurable (fun p : Ω × ℝ => X p.2.toNNReal p.1) (P.prod unitLeb) := by
  let approx : ℕ → Ω × ℝ → ℝ := fun m p =>
    let j : ℕ := ⌊(2 : ℝ) ^ m * p.2⌋.toNat
    X (((j : ℝ) / (2 : ℝ) ^ m).toNNReal) p.1
  have hm_app : ∀ m : ℕ, AEMeasurable (approx m) (P.prod unitLeb) := by
    intro m
    let g : ℕ → Ω × ℝ → ℝ := fun j p =>
      Set.indicator {q : Ω × ℝ | ⌊(2 : ℝ) ^ m * q.2⌋.toNat = j}
        (fun q => X (((j : ℝ) / (2 : ℝ) ^ m).toNNReal) q.1) p
    have hg : ∀ j : ℕ, AEMeasurable (g j) (P.prod unitLeb) := fun j => by
      have hset : MeasurableSet {q : Ω × ℝ | ⌊(2 : ℝ) ^ m * q.2⌋.toNat = j} := by
        by_cases hj : j = 0
        · subst hj
          have heq : {q : Ω × ℝ | ⌊(2 : ℝ) ^ m * q.2⌋.toNat = 0} =
              (fun q : Ω × ℝ => (2 : ℝ) ^ m * q.2) ⁻¹' Set.Iio 1 := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio,
              Int.toNat_eq_zero, Int.floor_le_iff, Int.cast_zero, zero_add]
          rw [heq]; exact (measurable_const.mul measurable_snd) measurableSet_Iio
        · have heq : {q : Ω × ℝ | ⌊(2 : ℝ) ^ m * q.2⌋.toNat = j} =
              (fun q : Ω × ℝ => (2 : ℝ) ^ m * q.2) ⁻¹' Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
            have : ⌊(2 : ℝ) ^ m * q.2⌋.toNat = j ↔ ⌊(2 : ℝ) ^ m * q.2⌋ = (j : ℤ) := by omega
            rw [this, Int.floor_eq_iff]; norm_cast
          rw [heq]; exact (measurable_const.mul measurable_snd) measurableSet_Ico
      have hval : AEMeasurable (fun q : Ω × ℝ => X (((j : ℝ) / (2 : ℝ) ^ m).toNNReal) q.1)
          (P.prod unitLeb) :=
        (hX.toIsPreBrownianReal.aemeasurable _).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      exact hval.indicator hset
    have hsum : ∀ p : Ω × ℝ, p.2 ∈ Set.Icc (0 : ℝ) 1 →
        approx m p = ∑ j ∈ Finset.range (2 ^ m + 1), g j p := by
      intro p ⟨hp0, hp1⟩
      have hle : ⌊(2 : ℝ) ^ m * p.2⌋.toNat < 2 ^ m + 1 := by
        have h1 : (2 : ℝ) ^ m * p.2 ≤ (2 : ℝ) ^ m := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
        have h2 : ⌊(2 : ℝ) ^ m * p.2⌋ ≤ (2 ^ m : ℕ) := by
          rw [Int.floor_le_iff]; push_cast; linarith
        have h3 : ⌊(2 : ℝ) ^ m * p.2⌋.toNat ≤ 2 ^ m := Int.toNat_le.2 h2
        omega
      rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ m * p.2⌋.toNat]
      · simp [g, approx]
      · intro j _ hne; simp [g, hne.symm]
      · intro h; exact absurd (Finset.mem_range.2 hle) h
    have hfin : AEMeasurable (fun p : Ω × ℝ => ∑ j ∈ Finset.range (2 ^ m + 1), g j p)
        (P.prod unitLeb) :=
      Finset.aemeasurable_fun_sum _ fun j _ => hg j
    refine hfin.congr ?_
    have hae2 : ∀ᵐ p ∂(P.prod unitLeb), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    exact hae2.mono fun p hp => (hsum p hp).symm
  have htend : ∀ᵐ p ∂(P.prod unitLeb),
      Tendsto (fun m => approx m p) atTop (nhds (X p.2.toNNReal p.1)) := by
    have hae1 : ∀ᵐ p ∂(P.prod unitLeb), Continuous (X · p.1) :=
      Measure.quasiMeasurePreserving_fst.ae hX.cont
    have hae2 : ∀ᵐ p ∂(P.prod unitLeb), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae1, hae2] with p hcont ⟨hp0, _⟩
    -- Direct squeeze: `t - 2^{-m} ≤ ⌊2^m t⌋ / 2^m ≤ t`
    have ht_sq : Tendsto (fun m : ℕ => ((⌊(2 : ℝ) ^ m * p.2⌋.toNat : ℝ) / (2 : ℝ) ^ m))
        atTop (nhds p.2) := by
      have hlow : Tendsto (fun m : ℕ => p.2 - ((2 : ℝ) ^ m)⁻¹) atTop (nhds p.2) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro m
        have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * p.2⌋ := Int.floor_nonneg.2 (by positivity)
        have htn : (⌊(2 : ℝ) ^ m * p.2⌋.toNat : ℝ) = (⌊(2 : ℝ) ^ m * p.2⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hf0
        dsimp only; rw [htn]
        have hlt := Int.sub_one_lt_floor ((2 : ℝ) ^ m * p.2)
        have hd := div_le_div_of_nonneg_right hlt.le hpow.le
        field_simp [hpow.ne'] at hd ⊢; linarith
      · intro m
        have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * p.2⌋ := Int.floor_nonneg.2 (by positivity)
        have htn : (⌊(2 : ℝ) ^ m * p.2⌋.toNat : ℝ) = (⌊(2 : ℝ) ^ m * p.2⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hf0
        dsimp only; rw [htn]
        exact (div_le_iff₀ hpow).2 (by linarith [Int.floor_le ((2 : ℝ) ^ m * p.2)])
    exact (hcont.tendsto p.2.toNNReal).comp (continuous_real_toNNReal.tendsto p.2 |>.comp ht_sq)
  exact aemeasurable_of_tendsto_metrizable_ae' hm_app htend

private noncomputable def closedSq (a₁ a₂ ε : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a₁ (a₁ + ε) ×ˢ Set.Icc a₂ (a₂ + ε)

private noncomputable def occTime {Ω : Type*} (B : ℝ≥0 → Ω → ℝ × ℝ) (ω : Ω)
    (Q : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  unitLeb {t : ℝ | B t.toNNReal ω ∈ Q}

private lemma lintegral_fintype_prod_indicator {k : ℕ} (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t : Fin k → ℝ, ∏ i : Fin k, g (t i) ∂(Measure.pi fun _ : Fin k => unitLeb) =
      (∫⁻ x : ℝ, g x ∂unitLeb) ^ k := by
  induction k with
  | zero => simp [unitLeb]
  | succ k ih =>
    have _ : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩
    have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin k => unitLeb) :=
      Measure.pi.instIsProbabilityMeasure _
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => unitLeb) 0
    have hprod_meas : Measurable (fun p : ℝ × (Fin k → ℝ) => g p.1 * ∏ i : Fin k, g (p.2 i)) :=
      (hg.comp measurable_fst).mul
        (Finset.measurable_prod _ fun i _ => hg.comp ((measurable_pi_apply i).comp measurable_snd))
    have hsplit : (∫⁻ t : Fin (k + 1) → ℝ, ∏ i : Fin (k + 1), g (t i)
          ∂(Measure.pi fun _ : Fin (k + 1) => unitLeb)) =
        ∫⁻ t : Fin (k + 1) → ℝ, g (t 0) * ∏ i : Fin k, g (t i.succ)
          ∂(Measure.pi fun _ : Fin (k + 1) => unitLeb) :=
      lintegral_congr fun t => Fin.prod_univ_succ (fun i => g (t i))
    rw [hsplit]
    have heq : ∫⁻ t : Fin (k + 1) → ℝ, g (t 0) * ∏ i : Fin k, g (t i.succ)
          ∂(Measure.pi fun _ : Fin (k + 1) => unitLeb) =
        ∫⁻ p : ℝ × (Fin k → ℝ), g p.1 * ∏ i : Fin k, g (p.2 i)
          ∂(unitLeb.prod (Measure.pi fun _ : Fin k => unitLeb)) := by
      rw [← hmp.map_eq, lintegral_map hprod_meas e.measurable]
      exact lintegral_congr fun t => by simp [e, Fin.tail]
    rw [heq, lintegral_prod _ hprod_meas.aemeasurable]
    have hinner_eq : ∀ x : ℝ,
        ∫⁻ z : Fin k → ℝ, g x * ∏ i : Fin k, g (z i) ∂(Measure.pi fun _ : Fin k => unitLeb) =
          g x * (∫⁻ y : ℝ, g y ∂unitLeb) ^ k := fun x => by
      have hmp' : Measurable (fun z : Fin k → ℝ => ∏ i : Fin k, g (z i)) :=
        Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
      rw [lintegral_const_mul (g x) hmp', ih]
    simp_rw [hinner_eq]
    rw [lintegral_mul_const _ hg, pow_succ']

private lemma occTime_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ × ℝ} (hB : IsBrownian2D B P) (a₁ a₂ ε : ℝ) :
    AEMeasurable (fun ω => occTime B ω (closedSq a₁ a₂ ε)) P := by
  have _ : IsProbabilityMeasure P := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have _ : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩
  have hj1 := joint_aemeasurable_of_brownian hB.1
  have hj2 := joint_aemeasurable_of_brownian hB.2.1
  have hj : AEMeasurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) (P.prod unitLeb) :=
    hj1.prodMk hj2
  have hQ : MeasurableSet (closedSq a₁ a₂ ε) := measurableSet_Icc.prod measurableSet_Icc
  let ind : Ω × ℝ → ℝ≥0∞ := Set.indicator
    ((fun p : Ω × ℝ => B p.2.toNNReal p.1) ⁻¹' closedSq a₁ a₂ ε) (fun _ => (1 : ℝ≥0∞))
  have hind : AEMeasurable ind (P.prod unitLeb) := by
    obtain ⟨g, hgm, hgae⟩ := hj
    have hgm_ind : Measurable (Set.indicator (g ⁻¹' closedSq a₁ a₂ ε) (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator (hgm hQ)
    refine ⟨_, hgm_ind, ?_⟩
    filter_upwards [hgae] with p hp
    dsimp only [ind]
    by_cases hmem : g p ∈ closedSq a₁ a₂ ε
    · rw [Set.indicator_of_mem (show p ∈ _ from by rwa [Set.mem_preimage, hp]),
        Set.indicator_of_mem (show p ∈ g ⁻¹' closedSq a₁ a₂ ε from hmem)]
    · rw [Set.indicator_of_notMem (show p ∉ _ from by rwa [Set.mem_preimage, hp]),
        Set.indicator_of_notMem (show p ∉ g ⁻¹' closedSq a₁ a₂ ε from hmem)]
  have hlint : AEMeasurable (fun ω => ∫⁻ t, ind (ω, t) ∂unitLeb) P :=
    hind.lintegral_prod_right'
  refine hlint.congr ?_
  filter_upwards [hB.1.cont, hB.2.1.cont] with ω hc1 hc2
  have hcont : Continuous (fun t : ℝ => B t.toNNReal ω) :=
    (hc1.prodMk hc2).comp continuous_real_toNNReal
  have hmset : MeasurableSet {t : ℝ | B t.toNNReal ω ∈ closedSq a₁ a₂ ε} :=
    isClosed_Icc.prod isClosed_Icc |>.preimage hcont |>.measurableSet
  change ∫⁻ t, Set.indicator {t : ℝ | B t.toNNReal ω ∈ closedSq a₁ a₂ ε} (fun _ => (1 : ℝ≥0∞)) t
      ∂unitLeb = unitLeb {t : ℝ | B t.toNNReal ω ∈ closedSq a₁ a₂ ε}
  rw [lintegral_indicator hmset, setLIntegral_one]

private lemma occTime_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ × ℝ} (hB : IsBrownian2D B P) (k : ℕ) (a₁ a₂ ε : ℝ)
    (hε : 0 < ε) (hδ1 : ε ^ 2 / (2 * Real.pi) ≤ 1) :
    ∫⁻ ω, (occTime B ω (closedSq a₁ a₂ ε)) ^ k ∂P ≤
      (k.factorial : ℝ≥0∞) *
        (ENNReal.ofReal
          ((ε ^ 2 / (2 * Real.pi)) * (1 - Real.log (ε ^ 2 / (2 * Real.pi))))) ^ k := by
  have _ : IsProbabilityMeasure P := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have _ : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩
  let νk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => unitLeb
  have _ : IsProbabilityMeasure νk := Measure.pi.instIsProbabilityMeasure _
  let Q := closedSq a₁ a₂ ε
  have hQ_closed : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  let δ := ε ^ 2 / (2 * Real.pi)
  have hδ0 : 0 < δ := by positivity
  -- Build a jointly measurable a.e.-equal version `B̃` of `(ω, t) ↦ B t.toNNReal ω`
  have hj : AEMeasurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) (P.prod unitLeb) :=
    (joint_aemeasurable_of_brownian hB.1).prodMk (joint_aemeasurable_of_brownian hB.2.1)
  let F : Ω × (Fin k → ℝ) → ℝ≥0∞ := fun p =>
    ∏ i : Fin k, Set.indicator Q (fun _ => (1 : ℝ≥0∞)) (B (p.2 i).toNNReal p.1)
  have hF_ae : AEMeasurable F (P.prod νk) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have hmp_i : MeasurePreserving (fun p : Ω × (Fin k → ℝ) => (p.1, p.2 i))
        (P.prod νk) (P.prod unitLeb) :=
      (MeasurePreserving.id P).prod (measurePreserving_eval (fun _ : Fin k => unitLeb) i)
    obtain ⟨g, hgm, hgae⟩ := hj
    refine ⟨fun p => Set.indicator Q (fun _ => (1 : ℝ≥0∞)) (g (p.1, p.2 i)),
      measurable_const.indicator (hQ_closed.measurableSet.preimage
        (hgm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))), ?_⟩
    filter_upwards [hmp_i.quasiMeasurePreserving.ae hgae] with p hp
    rw [show B (p.2 i).toNNReal p.1 = g (p.1, p.2 i) from hp]
  have hpow : ∀ᵐ ω ∂P, (occTime B ω Q) ^ k = ∫⁻ t : Fin k → ℝ, F (ω, t) ∂νk := by
    filter_upwards [hB.1.cont, hB.2.1.cont] with ω hc1 hc2
    have hcont : Continuous (fun t : ℝ => B t.toNNReal ω) :=
      (hc1.prodMk hc2).comp continuous_real_toNNReal
    have hm : Measurable (fun t : ℝ => Set.indicator Q (fun _ => (1 : ℝ≥0∞)) (B t.toNNReal ω)) :=
      measurable_const.indicator (hQ_closed.preimage hcont).measurableSet
    rw [lintegral_fintype_prod_indicator _ hm]
    congr 1
    have hmset : MeasurableSet {t : ℝ | B t.toNNReal ω ∈ Q} :=
      (hQ_closed.preimage hcont).measurableSet
    change unitLeb {t : ℝ | B t.toNNReal ω ∈ Q} =
      ∫⁻ t, Set.indicator {t : ℝ | B t.toNNReal ω ∈ Q} (fun _ => (1 : ℝ≥0∞)) t ∂unitLeb
    rw [lintegral_indicator hmset, setLIntegral_one]
  rw [lintegral_congr_ae hpow, ← lintegral_prod F hF_ae, lintegral_prod_symm F hF_ae]
  -- Cover `Fin k → ℝ` by the `k!` monotone cones via `Tuple.sort`
  let cone (σ : Equiv.Perm (Fin k)) : Set (Fin k → ℝ) := {t | Monotone (t ∘ σ)}
  have hcov : ∀ t : Fin k → ℝ, ∃ σ : Equiv.Perm (Fin k), t ∈ cone σ :=
    fun t => ⟨Tuple.sort t, Tuple.monotone_sort t⟩
  have hpt : ∀ t : Fin k → ℝ, (∫⁻ ω, F (ω, t) ∂P) ≤
      ∑ σ : Equiv.Perm (Fin k), Set.indicator (cone σ) (fun t => ∫⁻ ω, F (ω, t) ∂P) t := by
    intro t
    obtain ⟨σ, hσ⟩ := hcov t
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ σ) |>.trans'
      (by rw [Set.indicator_of_mem hσ])
  have hperm_eq : ∀ σ : Equiv.Perm (Fin k),
      ∫⁻ t, Set.indicator (cone σ) (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk =
      ∫⁻ t, Set.indicator {t : Fin k → ℝ | Monotone t} (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk := by
    intro σ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin k => unitLeb) σ.symm
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) σ.symm
    have hFi : ∀ (ω : Ω) (t : Fin k → ℝ), F (ω, t ∘ σ) = F (ω, t) := by
      intro ω t
      dsimp only [F]
      exact Equiv.prod_comp σ fun i => Set.indicator Q (fun _ => (1 : ℝ≥0∞)) (B (t i).toNNReal ω)
    have hmeas_int : AEMeasurable (fun t => ∫⁻ ω, F (ω, t) ∂P) νk := hF_ae.lintegral_prod_left'
    have hmon_m : MeasurableSet {t : Fin k → ℝ | Monotone t} := by
      have : {t : Fin k → ℝ | Monotone t} =
          ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {t | t i ≤ t j} := by
        ext t; simp [Monotone]
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ =>
          measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    have hsym : ∀ t : Fin k → ℝ, e t = t ∘ σ := by
      intro t; ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hmeas_ind : AEMeasurable
        (Set.indicator {t : Fin k → ℝ | Monotone t} (fun t => ∫⁻ ω, F (ω, t) ∂P))
        (Measure.map e νk) := by
      rw [hmp.map_eq]; exact hmeas_int.indicator hmon_m
    conv_rhs =>
      dsimp only [νk]
      rw [← hmp.map_eq]
    rw [lintegral_map' hmeas_ind e.measurable.aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [hsym t]
    by_cases h : Monotone (t ∘ σ)
    · rw [Set.indicator_of_mem (show t ∈ cone σ from h),
        Set.indicator_of_mem (show t ∘ σ ∈ {t : Fin k → ℝ | Monotone t} from h)]
      exact lintegral_congr fun ω => (hFi ω t).symm
    · rw [Set.indicator_of_notMem (show t ∉ cone σ from h),
        Set.indicator_of_notMem (show t ∘ σ ∉ {t : Fin k → ℝ | Monotone t} from h)]
  have hsum_le : ∫⁻ t, (∫⁻ ω, F (ω, t) ∂P) ∂νk ≤
      (k.factorial : ℝ≥0∞) *
        ∫⁻ t, Set.indicator {t : Fin k → ℝ | Monotone t} (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk := by
    calc ∫⁻ t, (∫⁻ ω, F (ω, t) ∂P) ∂νk
        ≤ ∫⁻ t, ∑ σ : Equiv.Perm (Fin k),
            Set.indicator (cone σ) (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk := lintegral_mono hpt
      _ = ∑ σ : Equiv.Perm (Fin k),
            ∫⁻ t, Set.indicator (cone σ) (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk := by
          refine lintegral_finsetSum' _ fun σ _ => ?_
          have hcm : MeasurableSet (cone σ) := by
            have : cone σ = ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {t | t (σ i) ≤ t (σ j)} := by
              ext t; simp [cone, Monotone]
            rw [this]
            exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
              MeasurableSet.iInter fun _ =>
                measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
          exact hF_ae.lintegral_prod_left'.indicator hcm
      _ = ∑ _σ : Equiv.Perm (Fin k),
            ∫⁻ t, Set.indicator {t : Fin k → ℝ | Monotone t} (fun t => ∫⁻ ω, F (ω, t) ∂P) t ∂νk :=
          Finset.sum_congr rfl fun σ _ => hperm_eq σ
      _ = (k.factorial : ℝ≥0∞) * _ := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
  refine hsum_le.trans (mul_le_mul' le_rfl ?_)
  have hae_t : ∀ᵐ t ∂νk, ∀ i : Fin k, t i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : {t : Fin k → ℝ | ¬ ∀ i : Fin k, t i ∈ Set.Icc (0 : ℝ) 1} ⊆
        (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) 1)ᶜ := fun t ht hm =>
      ht fun i => hm i (Set.mem_univ i)
    refine measure_mono_null hsub ?_
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
    dsimp only [νk]; rw [Measure.pi_pi]; simp [unitLeb]
  refine (lintegral_mono_ae (hae_t.mono fun t ht => ?_)).trans (simplex_phi_prod_le k hδ0 hδ1)
  by_cases hmt : Monotone t
  · rw [Set.indicator_of_mem hmt, Set.indicator_of_mem hmt]
    let τ : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (fun i => (t i).toNNReal)
    have hτ_mono : Monotone τ := by
      intro i j hij
      cases i using Fin.cases with
      | zero => exact bot_le
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (not_le.2 (Fin.succ_pos i'))
        | succ j' =>
          simp only [τ, Fin.cons_succ]
          exact Real.toNNReal_le_toNNReal (hmt (Fin.succ_le_succ_iff.1 hij))
    have hhit_eq : ∫⁻ ω, F (ω, t) ∂P =
        P {ω | ∀ i : Fin k, (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
          (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} := by
      have hset_m : NullMeasurableSet {ω | ∀ i : Fin k,
          (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
          (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} P := by
        have hSeq : {ω | ∀ i : Fin k,
            (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
            (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} =
            ⋂ i : Fin k, ({ω | (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε)} ∩
              {ω | (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)}) := by
          ext ω; simp
        rw [hSeq]
        exact NullMeasurableSet.iInter fun i =>
          ((hB.1.toIsPreBrownianReal.aemeasurable _).nullMeasurable measurableSet_Icc).inter
            ((hB.2.1.toIsPreBrownianReal.aemeasurable _).nullMeasurable measurableSet_Icc)
      have hFeq : ∀ ω, F (ω, t) = Set.indicator {ω | ∀ i : Fin k,
          (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
          (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        by_cases hmem : ∀ i : Fin k, (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
            (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)
        · rw [Set.indicator_of_mem (show ω ∈ {ω | ∀ i : Fin k,
            (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
            (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} from hmem)]
          refine Finset.prod_eq_one fun i _ => ?_
          have := hmem i
          simp only [τ, Fin.cons_succ] at this
          exact Set.indicator_of_mem (show B ((ω, t).2 i).toNNReal (ω, t).1 ∈ Q from this) _
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∀ i : Fin k,
            (B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
            (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)} from hmem)]
          obtain ⟨i, hi⟩ : ∃ i : Fin k, ¬ ((B (τ i.succ) ω).1 ∈ Set.Icc a₁ (a₁ + ε) ∧
              (B (τ i.succ) ω).2 ∈ Set.Icc a₂ (a₂ + ε)) := not_forall.1 hmem
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          apply Set.indicator_of_notMem
          intro hm; exact hi hm
      simp_rw [hFeq]
      rw [lintegral_indicator₀ hset_m, setLIntegral_one]
    rw [hhit_eq]
    refine (brownian2D_finite_square_le hB k τ hτ_mono rfl a₁ a₂ ε hε.le).trans_eq ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    have hti : (τ i.succ : ℝ) = t i := Real.coe_toNNReal (t i) (ht i).1
    have htp : (τ i.castSucc : ℝ) = if h : i.1 = 0 then 0 else t ⟨i.1 - 1, by omega⟩ := by
      split_ifs with h0
      · have hi0 : i.castSucc = 0 := Fin.ext h0
        rw [hi0]; simp [τ]
      · have : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin k).succ := by ext; simp; omega
        rw [this]; simp only [τ, Fin.cons_succ]
        exact Real.coe_toNNReal _ (ht _).1
    rw [hti, htp]
  · rw [Set.indicator_of_notMem hmt, Set.indicator_of_notMem hmt]

private noncomputable def dyadicSq (m : ℕ) (i j : ℤ) : Set (ℝ × ℝ) :=
  closedSq ((i : ℝ) * ((2 : ℝ) ^ m)⁻¹) ((j : ℝ) * ((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ m)⁻¹

private lemma ae_eventually_notMem_of_tsum_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℕ → Set α} (hs : ∑' n, μ (s n) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n := by
  have h0 := measure_limsup_atTop_eq_zero hs
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, x ∈ s n := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun _ hn => Classical.not_not.1 hn
  apply hx
  rw [limsup_eq_iInf_iSup_of_nat]
  refine Set.mem_iInter.2 fun N => ?_
  rcases Filter.frequently_atTop.1 hfreq N with ⟨n, hn, hxn⟩
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hn, hxn⟩⟩

private lemma brownian2D_ae_uniform_dyadic_occ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ × ℝ} (hB : IsBrownian2D B P) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ i j : ℤ,
      occTime B ω (dyadicSq m i j) ≤
        ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) := by
  have _ : IsProbabilityMeasure P := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hsingle : ∀ (m : ℕ), 1 ≤ m → ∀ (i j : ℤ),
      P {ω | ENNReal.ofReal (18 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) ≤
          occTime B ω (dyadicSq m i j)} ≤
        ENNReal.ofReal (((2 : ℝ) ^ (4 * m))⁻¹) := by
    intro m hm i j
    let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
    have hε : 0 < ε := by positivity
    let δ : ℝ := ε ^ 2 / (2 * Real.pi)
    have hδ0 : 0 < δ := by positivity
    have h2pi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h2pi_lt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hε_le : ε ^ 2 ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have : ε ≤ 1 := inv_le_one_of_one_le₀ this
      nlinarith
    have hδ1 : δ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hM_le : δ * (1 - Real.log δ) ≤ 2 * (m : ℝ) * ε ^ 2 := by
      have hlog_inv : -Real.log δ = Real.log (2 * Real.pi * (2 : ℝ) ^ (2 * m)) := by
        rw [← Real.log_inv]
        congr 1
        dsimp only [δ, ε]
        rw [inv_pow, inv_div, div_inv_eq_mul, ← pow_mul, mul_comm m 2]
      have hlog_2pi : Real.log (2 * Real.pi) ≤ 2 * Real.pi - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog_2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog_bd : 1 - Real.log δ ≤ 10 * (m : ℝ) := by
        rw [show 1 - Real.log δ = 1 + (-Real.log δ) by ring, hlog_inv,
          Real.log_mul (by linarith) (by positivity), Real.log_pow]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast
        nlinarith
      calc δ * (1 - Real.log δ) ≤ δ * (10 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_bd hδ0.le
        _ = (10 / (2 * Real.pi)) * (m : ℝ) * ε ^ 2 := by dsimp only [δ]; ring
        _ ≤ 2 * (m : ℝ) * ε ^ 2 := by
            have h10 : 10 / (2 * Real.pi) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
            have : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
            nlinarith
    let k : ℕ := 3 * m
    have hk_pos : 0 < k := by omega
    let M : ℝ := 2 * (m : ℝ) * ε ^ 2
    have hM_pos : 0 < M := by positivity
    let c : ℝ := Real.exp 1 * (k : ℝ) * M
    have hc_pos : 0 < c := by positivity
    have hc_le : c ≤ 18 * (m : ℝ) ^ 2 * ε ^ 2 := by
      have he3 : Real.exp 1 < 3 := by
        have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
        have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
          rw [← inv_inv (Real.exp (1 / 6 : ℝ)), ← Real.exp_neg]
          have : (Real.exp (-(1 / 6 : ℝ)))⁻¹ ≤ (5 / 6 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) h1
          linarith [show ((5 / 6 : ℝ))⁻¹ = 6 / 5 by norm_num]
        have h3 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos _).le h2 6
        have h4 : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4] at h3; norm_num at h3; linarith
      have hk_r : (k : ℝ) = 3 * (m : ℝ) := by exact_mod_cast rfl
      dsimp only [c, M]; rw [hk_r]
      have hmul := mul_le_mul_of_nonneg_right he3.le
        (show 0 ≤ 6 * (m : ℝ) ^ 2 * ε ^ 2 by positivity)
      linarith
    have hmarkov : P {ω | ENNReal.ofReal c ≤ occTime B ω (dyadicSq m i j)} ≤
        (∫⁻ ω, (occTime B ω (dyadicSq m i j)) ^ k ∂P) / (ENNReal.ofReal c) ^ k := by
      have hpow_mono : {ω | ENNReal.ofReal c ≤ occTime B ω (dyadicSq m i j)} ⊆
          {ω | (ENNReal.ofReal c) ^ k ≤ (occTime B ω (dyadicSq m i j)) ^ k} :=
        fun ω hω => by change (ENNReal.ofReal c) ^ k ≤ _; exact pow_le_pow_left' hω k
      refine (measure_mono hpow_mono).trans ?_
      have hne0 : (ENNReal.ofReal c) ^ k ≠ 0 := pow_ne_zero k (ENNReal.ofReal_pos.2 hc_pos).ne'
      have hnetop : (ENNReal.ofReal c) ^ k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).2 <| by
        rw [mul_comm]
        exact mul_meas_ge_le_lintegral₀ ((occTime_aemeasurable hB _ _ _).pow_const k) _
    have hmom := occTime_moment_le hB k ((i : ℝ) * ε) ((j : ℝ) * ε) ε hε hδ1
    have hmom2 : ∫⁻ ω, (occTime B ω (dyadicSq m i j)) ^ k ∂P ≤
        (k.factorial : ℝ≥0∞) * (ENNReal.ofReal M) ^ k :=
      hmom.trans (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hM_le) k))
    have hset_le : P {ω | ENNReal.ofReal (18 * (m : ℝ) ^ 2 * ε ^ 2) ≤
        occTime B ω (dyadicSq m i j)} ≤
        P {ω | ENNReal.ofReal c ≤ occTime B ω (dyadicSq m i j)} :=
      measure_mono fun ω hω => (ENNReal.ofReal_le_ofReal hc_le).trans hω
    refine hset_le.trans (hmarkov.trans ?_)
    have hfac_le : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    have he_gt : (16 : ℝ) ≤ (Real.exp 1) ^ 3 := by
      have hs : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 1 :=
        Real.sum_le_exp_of_nonneg (by norm_num) 4
      have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith
      have h16 : (16 : ℝ) ≤ (8 / 3 : ℝ) ^ 3 := by norm_num
      exact h16.trans (pow_le_pow_left₀ (by norm_num) h83 3)
    have hratio : (k.factorial : ℝ) * M ^ k / c ^ k ≤ ((2 : ℝ) ^ (4 * m))⁻¹ := by
      have hck : c ^ k = (Real.exp 1) ^ k * (k : ℝ) ^ k * M ^ k := by
        dsimp only [c]; ring
      rw [hck]
      have h1 : (k.factorial : ℝ) * M ^ k / ((Real.exp 1) ^ k * (k : ℝ) ^ k * M ^ k) ≤
          ((Real.exp 1) ^ k)⁻¹ := by
        have hpos1 : (0 : ℝ) < (Real.exp 1) ^ k := by positivity
        have hpos2 : (0 : ℝ) < (k : ℝ) ^ k := by positivity
        have hpos3 : (0 : ℝ) < M ^ k := by positivity
        rw [div_le_iff₀ (by positivity)]
        calc (k.factorial : ℝ) * M ^ k ≤ (k : ℝ) ^ k * M ^ k :=
              mul_le_mul_of_nonneg_right hfac_le hpos3.le
          _ = ((Real.exp 1) ^ k)⁻¹ * ((Real.exp 1) ^ k * (k : ℝ) ^ k * M ^ k) := by
              field_simp [hpos1.ne']
      have h2 : (2 : ℝ) ^ (4 * m) ≤ (Real.exp 1) ^ k := by
        dsimp only [k]
        rw [pow_mul (2 : ℝ) 4 m, pow_mul (Real.exp 1) 3 m]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num at he_gt ⊢; exact he_gt) m
      exact h1.trans (inv_anti₀ (by positivity) h2)
    have hr_enn : ((k.factorial : ℝ≥0∞) * (ENNReal.ofReal M) ^ k) / (ENNReal.ofReal c) ^ k =
        ENNReal.ofReal ((k.factorial : ℝ) * M ^ k / c ^ k) := by
      rw [← ENNReal.ofReal_pow hM_pos.le, ← ENNReal.ofReal_pow hc_pos.le,
        ← ENNReal.ofReal_natCast k.factorial,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_div_of_pos (pow_pos hc_pos k)]
    refine (ENNReal.div_le_div_right hmom2 _).trans ?_
    rw [hr_enn]
    exact ENNReal.ofReal_le_ofReal hratio
  -- For each radius `R : ℕ` (`R ≥ 1`), Borel-Cantelli over `m ≥ 1` and box `[-R*2^m-1, R*2^m+1]²`
  have hforR : ∀ R : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      ∀ i j : ℤ, |i| ≤ (R + 1 : ℤ) * 2 ^ m + 1 → |j| ≤ (R + 1 : ℤ) * 2 ^ m + 1 →
        occTime B ω (dyadicSq m i j) ≤
          ENNReal.ofReal (18 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) := by
    intro R
    let box (m : ℕ) : Finset ℤ :=
      Finset.Icc (-((R + 1 : ℤ) * 2 ^ m + 1)) ((R + 1 : ℤ) * 2 ^ m + 1)
    let bad (m : ℕ) : Set Ω :=
      if m = 0 then ∅
      else ⋃ i ∈ box m, ⋃ j ∈ box m,
        {ω | ENNReal.ofReal (18 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) ≤
          occTime B ω (dyadicSq m i j)}
    have hbad_le : ∀ m : ℕ, P (bad m) ≤
        ENNReal.ofReal (25 * ((R + 1 : ℝ)) ^ 2 * ((4 : ℝ)⁻¹) ^ m) := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp [bad]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        simp only [bad, hm0, ↓reduceIte]
        have hcard : (box m).card ≤ 5 * (R + 1) * 2 ^ m := by
          have : (box m).card = (2 * ((R + 1) * 2 ^ m + 1) + 1) := by
            simp only [box, Int.card_Icc]
            have heq : (R + 1 : ℤ) * 2 ^ m + 1 + 1 - -((R + 1 : ℤ) * 2 ^ m + 1) =
                ((2 * ((R + 1) * 2 ^ m + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq, Int.toNat_natCast]
          rw [this]
          have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          have : 2 * ((R + 1) * 2 ^ m + 1) + 1 = 2 * (R + 1) * 2 ^ m + 3 := by ring
          rw [this]
          nlinarith [show 1 ≤ (R + 1) * 2 ^ m by nlinarith]
        calc P (⋃ i ∈ box m, ⋃ j ∈ box m, _)
            ≤ ∑ i ∈ box m, P (⋃ j ∈ box m, _) := measure_biUnion_finset_le _ _
          _ ≤ ∑ i ∈ box m, ∑ j ∈ box m,
                P {ω | ENNReal.ofReal (18 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) ≤
                  occTime B ω (dyadicSq m i j)} :=
              Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ _i ∈ box m, ∑ _j ∈ box m, ENNReal.ofReal (((2 : ℝ) ^ (4 * m))⁻¹) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsingle m hm1 i j
          _ = ((box m).card : ℝ≥0∞) * ((box m).card : ℝ≥0∞) *
                ENNReal.ofReal (((2 : ℝ) ^ (4 * m))⁻¹) := by
              simp [Finset.sum_const, mul_assoc]
          _ ≤ ENNReal.ofReal ((5 * (R + 1 : ℝ) * (2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (4 * m))⁻¹) := by
              rw [ENNReal.ofReal_mul (sq_nonneg _), sq,
                ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul' (mul_le_mul' ?_ ?_) le_rfl <;>
              · rw [← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
          _ = ENNReal.ofReal (25 * ((R + 1 : ℝ)) ^ 2 * ((4 : ℝ)⁻¹) ^ m) := by
              congr 1
              have h4 : (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ m) ^ 2 * (4 : ℝ) ^ m := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
                congr 1; ring
              rw [h4, mul_inv, inv_pow]
              field_simp [(show (2 : ℝ) ^ m ≠ 0 by positivity)]
              ring
    have hsum : ∑' m : ℕ, P (bad m) ≠ ⊤ := by
      have hs : Summable (fun m : ℕ => 25 * ((R + 1 : ℝ)) ^ 2 * ((4 : ℝ)⁻¹) ^ m) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      have hts : ∑' m : ℕ, P (bad m) ≤
          ∑' m : ℕ, ENNReal.ofReal (25 * ((R + 1 : ℝ)) ^ 2 * ((4 : ℝ)⁻¹) ^ m) :=
        ENNReal.tsum_le_tsum hbad_le
      refine ne_top_of_le_ne_top ?_ hts
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    have hae_bc : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ω ∉ bad m :=
      ae_eventually_notMem_of_tsum_ne_top hsum
    filter_upwards [hae_bc] with ω hω
    filter_upwards [hω, eventually_ge_atTop 1] with m hm hm1 i j hi hj
    simp only [bad, Nat.ne_of_gt hm1, ↓reduceIte, Set.mem_iUnion, not_exists] at hm
    have him : i ∈ box m := Finset.mem_Icc.2 (abs_le.1 hi)
    have hjm : j ∈ box m := Finset.mem_Icc.2 (abs_le.1 hj)
    exact le_of_not_ge (hm i him j hjm)
  filter_upwards [ae_all_iff.2 hforR, hB.1.cont, hB.2.1.cont] with ω hall hc1 hc2
  -- By continuity on compact `[0, 1]`, find `R : ℕ` bounding `|B₁|, |B₂|` by `R + 1`
  have hbdd1 : BddAbove ((fun t : ℝ => |(B t.toNNReal ω).1|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (hc1.comp continuous_real_toNNReal).abs).bddAbove
  have hbdd2 : BddAbove ((fun t : ℝ => |(B t.toNNReal ω).2|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image (hc2.comp continuous_real_toNNReal).abs).bddAbove
  obtain ⟨M1, hM1⟩ := hbdd1
  obtain ⟨M2, hM2⟩ := hbdd2
  obtain ⟨R, hR⟩ := exists_nat_gt (max M1 M2)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(B t.toNNReal ω).1| ≤ (R + 1 : ℝ) ∧ |(B t.toNNReal ω).2| ≤ (R + 1 : ℝ) := fun t ht => by
    have h1 : |(B t.toNNReal ω).1| ≤ M1 := hM1 ⟨t, ht, rfl⟩
    have h2 : |(B t.toNNReal ω).2| ≤ M2 := hM2 ⟨t, ht, rfl⟩
    exact ⟨by linarith [le_max_left M1 M2], by linarith [le_max_right M1 M2]⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hall R)
  let C : ℝ := max 18 ((4 : ℝ) ^ m0)
  refine ⟨C, by positivity, fun m hm1 i j => ?_⟩
  by_cases hmm : m0 ≤ m
  · by_cases hbox : |i| ≤ (R + 1 : ℤ) * 2 ^ m + 1 ∧ |j| ≤ (R + 1 : ℤ) * 2 ^ m + 1
    · refine (hm0 m hmm i j hbox.1 hbox.2).trans (ENNReal.ofReal_le_ofReal ?_)
      have h18 : (18 : ℝ) ≤ C := le_max_left _ _
      have : 0 ≤ (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2 := by positivity
      nlinarith
    · have hemp : {t : ℝ | B t.toNNReal ω ∈ dyadicSq m i j} ∩ Set.Icc 0 1 = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hmem ht
        rcases hbound t ht with ⟨hb1, hb2⟩
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hi_le : |(i : ℝ)| ≤ (R + 1 : ℝ) * (2 : ℝ) ^ m + 1 := by
          rcases hmem.1 with ⟨hlo, hhi⟩
          have hlo' : (i : ℝ) ≤ (B t.toNNReal ω).1 * (2 : ℝ) ^ m := by
            have := mul_le_mul_of_nonneg_right hlo h2m.le
            field_simp [h2m.ne'] at this; linarith
          have hhi' : (B t.toNNReal ω).1 * (2 : ℝ) ^ m ≤ (i : ℝ) + 1 := by
            have := mul_le_mul_of_nonneg_right hhi h2m.le
            field_simp [h2m.ne'] at this; linarith
          rcases abs_le.1 hb1 with ⟨ha, hb⟩
          rw [abs_le]; constructor <;> nlinarith
        have hj_le : |(j : ℝ)| ≤ (R + 1 : ℝ) * (2 : ℝ) ^ m + 1 := by
          rcases hmem.2 with ⟨hlo, hhi⟩
          have hlo' : (j : ℝ) ≤ (B t.toNNReal ω).2 * (2 : ℝ) ^ m := by
            have := mul_le_mul_of_nonneg_right hlo h2m.le
            field_simp [h2m.ne'] at this; linarith
          have hhi' : (B t.toNNReal ω).2 * (2 : ℝ) ^ m ≤ (j : ℝ) + 1 := by
            have := mul_le_mul_of_nonneg_right hhi h2m.le
            field_simp [h2m.ne'] at this; linarith
          rcases abs_le.1 hb2 with ⟨ha, hb⟩
          rw [abs_le]; constructor <;> nlinarith
        have hi_z : |i| ≤ (R + 1 : ℤ) * 2 ^ m + 1 := by
          have : ((|i| : ℤ) : ℝ) ≤ (((R + 1 : ℤ) * 2 ^ m + 1 : ℤ) : ℝ) := by
            push_cast; exact hi_le
          exact_mod_cast this
        have hj_z : |j| ≤ (R + 1 : ℤ) * 2 ^ m + 1 := by
          have : ((|j| : ℤ) : ℝ) ≤ (((R + 1 : ℤ) * 2 ^ m + 1 : ℤ) : ℝ) := by
            push_cast; exact hj_le
          exact_mod_cast this
        exact hbox ⟨hi_z, hj_z⟩
      have h0 : occTime B ω (dyadicSq m i j) = 0 := by
        unfold occTime unitLeb
        rw [Measure.restrict_apply' measurableSet_Icc, hemp, measure_empty]
      rw [h0]; exact bot_le
  · have hlt : m < m0 := lt_of_not_ge hmm
    have hle1 : occTime B ω (dyadicSq m i j) ≤ 1 := by
      calc occTime B ω (dyadicSq m i j) ≤ unitLeb Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp [unitLeb]
    refine hle1.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4m : (4 : ℝ) ^ m ≤ C :=
      (pow_le_pow_right₀ (by norm_num) hlt.le).trans (le_max_right _ _)
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h4eq : (4 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ ^ 2 = 1 := by
      rw [inv_pow, ← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m]
      field_simp [(show (2 : ℝ) ^ (m * 2) ≠ 0 by positivity)]
    calc (1 : ℝ) = (4 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ ^ 2 := h4eq.symm
      _ ≤ C * 1 * ((2 : ℝ) ^ m)⁻¹ ^ 2 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right h4m (by positivity)
      _ ≤ C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (m : ℝ) ^ 2) (by positivity))
            (by positivity)

-- 6. Base-b transfer, deterministic Borel-Cantelli lower bound, and upper bound -> limit 2

private lemma occ_base_sq_le {f : ℝ → ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hdy : ∀ m : ℕ, 1 ≤ m → ∀ i j : ℤ,
      unitLeb {t : ℝ | f t ∈ dyadicSq m i j} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2))
    {b : ℕ} (hb : 2 ≤ b) {r : ℕ} (hr : 1 ≤ r) (i j : ℤ) :
    unitLeb {t : ℝ | f t ∈ closedSq ((i : ℝ) * ((b : ℝ) ^ r)⁻¹)
        ((j : ℝ) * ((b : ℝ) ^ r)⁻¹) ((b : ℝ) ^ r)⁻¹} ≤
      ENNReal.ofReal (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
        ((b : ℝ) ^ r)⁻¹ ^ 2) := by
  let m : ℕ := Nat.log 2 (b ^ r)
  have hbr_ge2 : 2 ≤ b ^ r := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ r := Nat.pow_le_pow_right (by omega) hr
  have hm1 : 1 ≤ m := by
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by simpa using hbr_ge2)
  have h2m_le : (2 : ℝ) ^ m ≤ (b : ℝ) ^ r := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : b ^ r ≠ 0)
  have hbr_lt : (b : ℝ) ^ r < (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (b ^ r)
  have hstep : ((b : ℝ) ^ r)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) h2m_le
  let i0 : ℤ := ⌊(i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m⌋
  let j0 : ℤ := ⌊(j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m⌋
  have hcov : closedSq ((i : ℝ) * ((b : ℝ) ^ r)⁻¹) ((j : ℝ) * ((b : ℝ) ^ r)⁻¹) ((b : ℝ) ^ r)⁻¹ ⊆
      ⋃ di ∈ ({0, 1} : Finset ℤ), ⋃ dj ∈ ({0, 1} : Finset ℤ),
        dyadicSq m (i0 + di) (j0 + dj) := by
    intro x ⟨hx1, hx2⟩
    have h1 : ∃ di ∈ ({0, 1} : Finset ℤ),
        x.1 ∈ Set.Icc (((i0 + di : ℤ) : ℝ) * ((2 : ℝ) ^ m)⁻¹)
          (((i0 + di : ℤ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ + ((2 : ℝ) ^ m)⁻¹) := by
      have h2mp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hfl := Int.floor_le ((i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m)
      have hfl2 := Int.sub_one_lt_floor ((i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m)
      have hlo : (i0 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ x.1 := by
        have hmul := mul_le_mul_of_nonneg_right hfl (inv_nonneg.2 h2mp.le)
        have hcan : (i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ =
            (i : ℝ) * ((b : ℝ) ^ r)⁻¹ := by
          rw [mul_assoc ((i : ℝ) * ((b : ℝ) ^ r)⁻¹), mul_inv_cancel₀ h2mp.ne', mul_one]
        rw [hcan] at hmul
        linarith [hx1.1]
      have hhi : x.1 ≤ ((i0 : ℝ) + 2) * ((2 : ℝ) ^ m)⁻¹ := by
        have hlt : (i : ℝ) * ((b : ℝ) ^ r)⁻¹ < ((i0 : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ := by
          have hmul := mul_lt_mul_of_pos_right
            (by linarith : (i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m < (i0 : ℝ) + 1)
            (inv_pos.2 h2mp)
          have hcan : (i : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ =
              (i : ℝ) * ((b : ℝ) ^ r)⁻¹ := by
            rw [mul_assoc ((i : ℝ) * ((b : ℝ) ^ r)⁻¹), mul_inv_cancel₀ h2mp.ne', mul_one]
          rwa [hcan] at hmul
        linarith [hx1.2, hstep]
      by_cases hm : x.1 ≤ (i0 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + ((2 : ℝ) ^ m)⁻¹
      · exact ⟨0, by simp, by simpa using hlo, by simpa using hm⟩
      · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩
    have h2 : ∃ dj ∈ ({0, 1} : Finset ℤ),
        x.2 ∈ Set.Icc (((j0 + dj : ℤ) : ℝ) * ((2 : ℝ) ^ m)⁻¹)
          (((j0 + dj : ℤ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ + ((2 : ℝ) ^ m)⁻¹) := by
      have h2mp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hfl := Int.floor_le ((j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m)
      have hfl2 := Int.sub_one_lt_floor ((j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m)
      have hlo : (j0 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ x.2 := by
        have hmul := mul_le_mul_of_nonneg_right hfl (inv_nonneg.2 h2mp.le)
        have hcan : (j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ =
            (j : ℝ) * ((b : ℝ) ^ r)⁻¹ := by
          rw [mul_assoc ((j : ℝ) * ((b : ℝ) ^ r)⁻¹), mul_inv_cancel₀ h2mp.ne', mul_one]
        rw [hcan] at hmul
        linarith [hx2.1]
      have hhi : x.2 ≤ ((j0 : ℝ) + 2) * ((2 : ℝ) ^ m)⁻¹ := by
        have hlt : (j : ℝ) * ((b : ℝ) ^ r)⁻¹ < ((j0 : ℝ) + 1) * ((2 : ℝ) ^ m)⁻¹ := by
          have hmul := mul_lt_mul_of_pos_right
            (by linarith : (j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m < (j0 : ℝ) + 1)
            (inv_pos.2 h2mp)
          have hcan : (j : ℝ) * ((b : ℝ) ^ r)⁻¹ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ =
              (j : ℝ) * ((b : ℝ) ^ r)⁻¹ := by
            rw [mul_assoc ((j : ℝ) * ((b : ℝ) ^ r)⁻¹), mul_inv_cancel₀ h2mp.ne', mul_one]
          rwa [hcan] at hmul
        linarith [hx2.2, hstep]
      by_cases hm : x.2 ≤ (j0 : ℝ) * ((2 : ℝ) ^ m)⁻¹ + ((2 : ℝ) ^ m)⁻¹
      · exact ⟨0, by simp, by simpa using hlo, by simpa using hm⟩
      · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩
    rcases h1 with ⟨di, hdi, hx1'⟩
    rcases h2 with ⟨dj, hdj, hx2'⟩
    exact Set.mem_biUnion hdi (Set.mem_biUnion hdj ⟨hx1', hx2'⟩)
  have hpre : {t : ℝ | f t ∈ closedSq _ _ _} ⊆
      ⋃ di ∈ ({0, 1} : Finset ℤ), ⋃ dj ∈ ({0, 1} : Finset ℤ),
        {t : ℝ | f t ∈ dyadicSq m (i0 + di) (j0 + dj)} := fun t ht => by
    have := hcov ht
    simpa using this
  have hlog_m : (m : ℝ) ≤ (r : ℝ) * (Real.log b / Real.log 2) + 1 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlm := Real.log_le_log (by positivity) h2m_le
    rw [Real.log_pow, Real.log_pow] at hlm
    have : (m : ℝ) ≤ (r : ℝ) * (Real.log b / Real.log 2) := by
      rw [mul_div_assoc', le_div_iff₀ hl2]; linarith
    linarith
  have hinv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 2 * ((b : ℝ) ^ r)⁻¹ := by
    have h2mp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hbrp : (0 : ℝ) < (b : ℝ) ^ r := by positivity
    rw [pow_succ] at hbr_lt
    field_simp [h2mp.ne', hbrp.ne']; linarith
  calc unitLeb {t : ℝ | f t ∈ closedSq _ _ _}
      ≤ ∑ di ∈ ({0, 1} : Finset ℤ), unitLeb (⋃ dj ∈ ({0, 1} : Finset ℤ),
          {t : ℝ | f t ∈ dyadicSq m (i0 + di) (j0 + dj)}) :=
        (measure_mono hpre).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ di ∈ ({0, 1} : Finset ℤ), ∑ dj ∈ ({0, 1} : Finset ℤ),
          unitLeb {t : ℝ | f t ∈ dyadicSq m (i0 + di) (j0 + dj)} :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _di ∈ ({0, 1} : Finset ℤ), ∑ _dj ∈ ({0, 1} : Finset ℤ),
          ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) :=
        Finset.sum_le_sum fun di _ => Finset.sum_le_sum fun dj _ => hdy m hm1 _ _
    _ = 4 * ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) := by
        simp; ring
    _ = ENNReal.ofReal (4 * (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2)) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
          ((b : ℝ) ^ r)⁻¹ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm_sq : (m : ℝ) ^ 2 ≤ ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) hlog_m 2
        have hi_sq : ((2 : ℝ) ^ m)⁻¹ ^ 2 ≤ 4 * ((b : ℝ) ^ r)⁻¹ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hinv_le 2; linarith
        calc 4 * (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2)
            ≤ 4 * (C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                (4 * ((b : ℝ) ^ r)⁻¹ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul
                (mul_le_mul_of_nonneg_left hm_sq hC.le) hi_sq (by positivity) (by positivity))
                (by norm_num)
          _ = 16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                ((b : ℝ) ^ r)⁻¹ ^ 2 := by ring

private lemma summable_poly_mul_geom {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Summable (fun r : ℕ => ((r : ℝ) + 1) ^ 2 * α ^ r) := by
  have ht : Tendsto (fun r : ℕ => ((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 1) ^ 2 * α)
      atTop (nhds (1 * α)) := by
    have hq : Tendsto (fun r : ℕ => ((r : ℝ) + 2) / ((r : ℝ) + 1)) atTop (nhds 1) := by
      have : (fun r : ℕ => ((r : ℝ) + 2) / ((r : ℝ) + 1)) =
          fun r : ℕ => 1 + ((r : ℝ) + 1)⁻¹ := by
        ext r; field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]; ring
      rw [this]
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have hq2 := hq.pow 2
    simp only [one_pow, div_pow] at hq2
    exact hq2.mul_const α
  rw [one_mul] at ht
  let ρ := (α + 1) / 2
  have hαρ : α < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds hαρ))
  have hstep : ∀ n : ℕ, ((N + n : ℕ) + 1 : ℝ) ^ 2 * α ^ (N + n) ≤
      (((N : ℝ) + 1) ^ 2 * α ^ N) * ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hn := hN (N + n) (by omega)
      have hpos : 0 < ((N + n : ℕ) + 1 : ℝ) ^ 2 := by positivity
      have hmul : ((N + n : ℕ) + 2 : ℝ) ^ 2 * α ≤
          ρ * ((N + n : ℕ) + 1 : ℝ) ^ 2 := by
        have := (mul_lt_mul_of_pos_right hn hpos).le
        field_simp [hpos.ne'] at this ⊢; linarith
      calc ((N + (n + 1) : ℕ) + 1 : ℝ) ^ 2 * α ^ (N + (n + 1))
          = ((N + n : ℕ) + 2 : ℝ) ^ 2 * α * α ^ (N + n) := by
              push_cast [Nat.add_assoc]; rw [pow_succ]; ring
        _ ≤ ρ * (((N + n : ℕ) + 1 : ℝ) ^ 2 * α ^ (N + n)) := by
              have : 0 ≤ α ^ (N + n) := by positivity
              nlinarith
        _ ≤ ρ * ((((N : ℝ) + 1) ^ 2 * α ^ N) * ρ ^ n) :=
              mul_le_mul_of_nonneg_left ihn hρ0.le
        _ = (((N : ℝ) + 1) ^ 2 * α ^ N) * ρ ^ (n + 1) := by rw [pow_succ]; ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => by simpa [Nat.add_comm] using hstep n) ?_
  exact (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _

private lemma real_log_div_id_tendsto_zero :
    Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 2) / (r : ℝ)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r : ℕ => 2 * (Real.sqrt ((r : ℝ) + 2)) / (r : ℝ)) atTop (nhds 0) by
      have h1 : Tendsto (fun r : ℕ => ((r : ℝ) + 2) / (r : ℝ) ^ 2) atTop (nhds 0) := by
        have : ∀ r : ℕ, 1 ≤ r → ((r : ℝ) + 2) / (r : ℝ) ^ 2 =
            ((r : ℝ))⁻¹ + 2 * (((r : ℝ))⁻¹) ^ 2 := fun r hr => by
          have hrp : (r : ℝ) ≠ 0 := by positivity
          field_simp [hrp]
        refine Tendsto.congr' (eventually_atTop.2 ⟨1, fun r hr => (this r hr).symm⟩) ?_
        have hi : Tendsto (fun r : ℕ => ((r : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa using hi.add ((hi.pow 2).const_mul 2)
      have hs : Tendsto (fun r : ℕ => 2 * Real.sqrt (((r : ℝ) + 2) / (r : ℝ) ^ 2))
          atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h1).const_mul 2
      refine hs.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hrp.le, mul_div_assoc'])
    (eventually_atTop.2 ⟨1, fun r hr => div_nonneg (Real.log_nonneg (by
      have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith)) (Nat.cast_nonneg r)⟩)
    (eventually_atTop.2 ⟨1, fun r hr => by
      have hpos : 0 < Real.sqrt ((r : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
      have hlog : Real.log ((r : ℝ) + 2) ≤ 2 * Real.sqrt ((r : ℝ) + 2) := by
        have := Real.log_le_sub_one_of_pos hpos
        have hsq : Real.log ((r : ℝ) + 2) = 2 * Real.log (Real.sqrt ((r : ℝ) + 2)) := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt ((r : ℝ) + 2)) =
              ((2 : ℕ) : ℝ) * Real.log (Real.sqrt ((r : ℝ) + 2)) by norm_num,
            ← Real.log_pow, Real.sq_sqrt (by positivity)]
        linarith
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg r)⟩)

private lemma nat_log_le_real_div {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    (Nat.log a n : ℝ) ≤ Real.log (n : ℝ) / Real.log (a : ℝ) := by
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hp : (a : ℝ) ^ Nat.log a n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self a (by omega)
  have hlm := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlm
  exact (le_div_iff₀ hla).2 hlm

private lemma deterministic_lower_trunc {f : ℝ → ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hdy : ∀ m : ℕ, 1 ≤ m → ∀ i j : ℤ,
      unitLeb {t : ℝ | f t ∈ dyadicSq m i j} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2))
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (U : List (Fin a) →. (Bool × ℕ) × (Bool × ℕ)) :
    ∀ᵐ t ∂unitLeb, ∀ k : ℕ, ∀ᶠ r : ℕ in atTop,
      ((2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * (Real.log b / Real.log a) - 1) ≤
        ((kolmTrunc a b U r (f t)).toNat : ℝ) ∨ kolmTrunc a b U r (f t) = ⊤ := by
  rw [ae_all_iff]
  intro k
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let γ : ℝ := Real.log b / Real.log a
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by exact_mod_cast (show 1 < b by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))
  let bad (r : ℕ) : Set ℝ :=
    if r = 0 then ∅
    else {t : ℝ | kolmTrunc a b U r (f t) <
      (Nat.floor ((2 - ε) * (r : ℝ) * γ) : ℕ∞)}
  have hbad_le : ∀ r : ℕ, unitLeb (bad r) ≤
      ENNReal.ofReal (16 * C * (max (Real.log b / Real.log 2) 1) ^ 2 *
        (((r : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (-ε)) ^ r)) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [bad]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      simp only [bad, hr0, ↓reduceIte]
      let m := Nat.floor ((2 - ε) * (r : ℝ) * γ)
      obtain ⟨S, hScard, hSmem⟩ := exists_finset_kolm_lt ha U m
      let toInt (s : Bool × ℕ) : ℤ := if s.1 then -(s.2 : ℤ) else (s.2 : ℤ)
      have hsub : {t : ℝ | kolmTrunc a b U r (f t) < (m : ℕ∞)} ⊆
          ⋃ y ∈ S, {t : ℝ | f t ∈ closedSq ((toInt y.1 : ℝ) * ((b : ℝ) ^ r)⁻¹)
            ((toInt y.2 : ℝ) * ((b : ℝ) ^ r)⁻¹) ((b : ℝ) ^ r)⁻¹} := by
        intro t ht
        have hmem : truncPair b r (f t) ∈ S := hSmem _ ht
        refine Set.mem_biUnion hmem ?_
        have hinv : ∀ z : ℤ, toInt (intToSigned z) = z := fun z => by
          dsimp only [toInt, intToSigned]
          by_cases h : z < 0
          · rw [if_pos h, if_pos rfl]
            have := Int.ofNat_natAbs_of_nonpos h.le; omega
          · rw [if_neg h, if_neg Bool.false_ne_true]
            exact Int.natAbs_of_nonneg (not_lt.1 h)
        simp only [truncPair, hinv, closedSq, Set.mem_prod, Set.mem_Icc]
        have hbr : (0 : ℝ) < (b : ℝ) ^ r := by positivity
        constructor
        · constructor
          · have := Int.floor_le ((b : ℝ) ^ r * (f t).1)
            field_simp [hbr.ne']; linarith
          · have hfl := (Int.sub_one_lt_floor ((b : ℝ) ^ r * (f t).1)).le
            have hmul := mul_le_mul_of_nonneg_right hfl (inv_nonneg.2 hbr.le)
            have hcan : ((b : ℝ) ^ r * (f t).1 - 1) * ((b : ℝ) ^ r)⁻¹ =
                (f t).1 - ((b : ℝ) ^ r)⁻¹ := by
              rw [sub_mul, one_mul, mul_comm ((b : ℝ) ^ r), mul_assoc,
                mul_inv_cancel₀ hbr.ne', mul_one]
            rw [hcan] at hmul; linarith
        · constructor
          · have := Int.floor_le ((b : ℝ) ^ r * (f t).2)
            field_simp [hbr.ne']; linarith
          · have hfl := (Int.sub_one_lt_floor ((b : ℝ) ^ r * (f t).2)).le
            have hmul := mul_le_mul_of_nonneg_right hfl (inv_nonneg.2 hbr.le)
            have hcan : ((b : ℝ) ^ r * (f t).2 - 1) * ((b : ℝ) ^ r)⁻¹ =
                (f t).2 - ((b : ℝ) ^ r)⁻¹ := by
              rw [sub_mul, one_mul, mul_comm ((b : ℝ) ^ r), mul_assoc,
                mul_inv_cancel₀ hbr.ne', mul_one]
            rw [hcan] at hmul; linarith
      have ham_le : (a : ℝ) ^ m ≤ (b : ℝ) ^ ((2 - ε) * (r : ℝ)) := by
        have hm_r : (m : ℝ) ≤ (2 - ε) * (r : ℝ) * γ :=
          Nat.floor_le (by
            have hε1 : ε ≤ 1 := by
              dsimp only [ε]
              exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
            exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg r)) hγ_pos.le)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
        have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos hb_pos]
        refine Real.exp_le_exp.2 ?_
        have hla : Real.log (a : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < a by omega))).ne'
        have hlap : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
        have := mul_le_mul_of_nonneg_right hm_r hlap.le
        dsimp only [γ] at this
        field_simp [hla] at this ⊢; linarith
      have hcard_r : (S.card : ℝ) ≤ (b : ℝ) ^ ((2 - ε) * (r : ℝ)) :=
        (show (S.card : ℝ) ≤ (a : ℝ) ^ m by exact_mod_cast hScard).trans ham_le
      calc unitLeb {t : ℝ | kolmTrunc a b U r (f t) < (m : ℕ∞)}
          ≤ ∑ y ∈ S, unitLeb {t : ℝ | f t ∈ closedSq ((toInt y.1 : ℝ) * ((b : ℝ) ^ r)⁻¹)
              ((toInt y.2 : ℝ) * ((b : ℝ) ^ r)⁻¹) ((b : ℝ) ^ r)⁻¹} :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _y ∈ S, ENNReal.ofReal (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
              ((b : ℝ) ^ r)⁻¹ ^ 2) :=
            Finset.sum_le_sum fun _ _ => occ_base_sq_le hC hdy hb hr1 _ _
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (16 * C *
              ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 * ((b : ℝ) ^ r)⁻¹ ^ 2) := by
            simp [Finset.sum_const]
        _ ≤ ENNReal.ofReal ((b : ℝ) ^ ((2 - ε) * (r : ℝ)) *
              (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                ((b : ℝ) ^ r)⁻¹ ^ 2)) := by
            rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_r (by positivity))
        _ ≤ ENNReal.ofReal (16 * C * (max (Real.log b / Real.log 2) 1) ^ 2 *
              (((r : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (-ε)) ^ r)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_eq : (b : ℝ) ^ ((2 - ε) * (r : ℝ)) * ((b : ℝ) ^ r)⁻¹ ^ 2 =
                ((b : ℝ) ^ (-ε)) ^ r := by
              have hbp : (0 : ℝ) < (b : ℝ) := by positivity
              rw [← Real.rpow_natCast ((b : ℝ) ^ (-ε)) r, ← Real.rpow_mul hbp.le,
                inv_pow, ← pow_mul, ← Real.rpow_natCast (b : ℝ) (r * 2),
                ← Real.rpow_neg hbp.le, ← Real.rpow_add hbp]
              congr 1; push_cast; ring
            have hlin : (r : ℝ) * (Real.log b / Real.log 2) + 1 ≤
                max (Real.log b / Real.log 2) 1 * ((r : ℝ) + 1) := by
              nlinarith [le_max_left (Real.log b / Real.log 2) 1,
                le_max_right (Real.log b / Real.log 2) 1, Nat.cast_nonneg (α := ℝ) r]
            have hsq := pow_le_pow_left₀ (by
              have : 0 ≤ Real.log b / Real.log 2 := div_nonneg
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega)))
                (Real.log_pos (by norm_num)).le
              positivity) hlin 2
            rw [mul_pow] at hsq
            calc (b : ℝ) ^ ((2 - ε) * (r : ℝ)) *
                    (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                      ((b : ℝ) ^ r)⁻¹ ^ 2)
                = 16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                    ((b : ℝ) ^ ((2 - ε) * (r : ℝ)) * ((b : ℝ) ^ r)⁻¹ ^ 2) := by ring
              _ = 16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                    ((b : ℝ) ^ (-ε)) ^ r := by rw [hpow_eq]
              _ ≤ 16 * C * ((max (Real.log b / Real.log 2) 1) ^ 2 * ((r : ℝ) + 1) ^ 2) *
                    ((b : ℝ) ^ (-ε)) ^ r :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
              _ = _ := by ring
  have hα_lt1 : (b : ℝ) ^ (-ε) < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < b by omega)) (by linarith)
  have hsum : ∑' r : ℕ, unitLeb (bad r) ≠ ⊤ := by
    have hs := (summable_poly_mul_geom (by positivity) hα_lt1).mul_left
      (16 * C * (max (Real.log b / Real.log 2) 1) ^ 2)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ t ∂unitLeb, ∀ᶠ r : ℕ in atTop, t ∉ bad r :=
    ae_eventually_notMem_of_tsum_ne_top hsum
  -- Note `Nat.floor (x) ≥ x - 1`; use `k' = 2 * k + 1` or absorb `-1` via `r` large!
  -- Actually shift `k` right after, or directly handle `t ∉ bad r` below:
  filter_upwards [hae] with t ht
  -- We prove for `k`: actually `m = ⌊(2 - ε) r γ⌋` only gives `≥ (2 - ε) r γ - 1`;
  -- re-apply with `2 * (k + 1)`? Instead keep this exact lemma with `- 1`!
  filter_upwards [ht, eventually_ge_atTop 1] with r hr hr1
  simp only [bad, Nat.ne_of_gt hr1, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at hr
  cases hk_eq : kolmTrunc a b U r (f t) with
  | top => exact Or.inr rfl
  | coe n =>
    left
    rw [hk_eq] at hr
    have hnm : Nat.floor ((2 - ε) * (r : ℝ) * γ) ≤ n := by exact_mod_cast hr
    have hfl : (2 - ε) * (r : ℝ) * γ - 1 ≤ (n : ℝ) := by
      have := (Nat.lt_floor_add_one ((2 - ε) * (r : ℝ) * γ)).le
      have hnr : (Nat.floor ((2 - ε) * (r : ℝ) * γ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
      linarith
    rw [ENat.toNat_natCast]; exact hfl

-- Clean version using `2k + 1` to drop `- 1` for both `kolmTrunc` and `kolmBall`!
private lemma deterministic_lower_ball {f : ℝ → ℝ × ℝ} {C : ℝ} (hC : 0 < C)
    (hdy : ∀ m : ℕ, 1 ≤ m → ∀ i j : ℤ,
      unitLeb {t : ℝ | f t ∈ dyadicSq m i j} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2))
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (U : List (Fin a) →. RatCode × RatCode) :
    ∀ᵐ t ∂unitLeb, ∀ k : ℕ, ∀ᶠ r : ℕ in atTop,
      ((2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * (Real.log b / Real.log a) - 1) ≤
        ((kolmBall a b U r (f t)).toNat : ℝ) ∨ kolmBall a b U r (f t) = ⊤ := by
  rw [ae_all_iff]
  intro k
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  let γ : ℝ := Real.log b / Real.log a
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by exact_mod_cast (show 1 < b by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))
  let bad (r : ℕ) : Set ℝ :=
    if r = 0 then ∅
    else {t : ℝ | kolmBall a b U r (f t) < (Nat.floor ((2 - ε) * (r : ℝ) * γ) : ℕ∞)}
  have hbad_le : ∀ r : ℕ, unitLeb (bad r) ≤
      ENNReal.ofReal (9 * 16 * C * (max (Real.log b / Real.log 2) 1) ^ 2 *
        (((r : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (-ε)) ^ r)) := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [bad]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      simp only [bad, hr0, ↓reduceIte]
      let m := Nat.floor ((2 - ε) * (r : ℝ) * γ)
      obtain ⟨S, hScard, hSmem⟩ := exists_finset_kolm_lt ha U m
      let nbr : Finset ℤ := {-1, 0, 1}
      have hsub : {t : ℝ | kolmBall a b U r (f t) < (m : ℕ∞)} ⊆
          ⋃ q ∈ S, ⋃ di ∈ nbr, ⋃ dj ∈ nbr,
            {t : ℝ | f t ∈ closedSq
              (((⌊(b : ℝ) ^ r * ratCodeToReal q.1⌋ + di : ℤ) : ℝ) * ((b : ℝ) ^ r)⁻¹)
              (((⌊(b : ℝ) ^ r * ratCodeToReal q.2⌋ + dj : ℤ) : ℝ) * ((b : ℝ) ^ r)⁻¹)
              ((b : ℝ) ^ r)⁻¹} := by
        intro t ht
        change sInf _ < (m : ℕ∞) at ht
        rw [sInf_lt_iff] at ht
        rcases ht with ⟨l, ⟨q, hball, rfl⟩, hlm⟩
        have hqS : q ∈ S := hSmem q hlm
        have hbr : (0 : ℝ) < (b : ℝ) ^ r := by positivity
        have hd1 : |ratCodeToReal q.1 - (f t).1| ≤ ((b : ℝ) ^ r)⁻¹ := by
          have : (ratCodeToReal q.1 - (f t).1) ^ 2 ≤ ((b : ℝ) ^ r)⁻¹ ^ 2 := by
            linarith [sq_nonneg (ratCodeToReal q.2 - (f t).2)]
          rw [← Real.sqrt_sq_eq_abs,
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((b : ℝ) ^ r)⁻¹)]
          exact Real.sqrt_le_sqrt this
        have hd2 : |ratCodeToReal q.2 - (f t).2| ≤ ((b : ℝ) ^ r)⁻¹ := by
          have : (ratCodeToReal q.2 - (f t).2) ^ 2 ≤ ((b : ℝ) ^ r)⁻¹ ^ 2 := by
            linarith [sq_nonneg (ratCodeToReal q.1 - (f t).1)]
          rw [← Real.sqrt_sq_eq_abs,
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((b : ℝ) ^ r)⁻¹)]
          exact Real.sqrt_le_sqrt this
        have hpick : ∀ (u v : ℝ), |u - v| ≤ ((b : ℝ) ^ r)⁻¹ →
            ∃ d ∈ nbr, v ∈ Set.Icc (((⌊(b : ℝ) ^ r * u⌋ + d : ℤ) : ℝ) * ((b : ℝ) ^ r)⁻¹)
              (((⌊(b : ℝ) ^ r * u⌋ + d : ℤ) : ℝ) * ((b : ℝ) ^ r)⁻¹ + ((b : ℝ) ^ r)⁻¹) := by
          intro u v huv
          let iu := ⌊(b : ℝ) ^ r * u⌋
          let iv := ⌊(b : ℝ) ^ r * v⌋
          have hdiff : |(b : ℝ) ^ r * u - (b : ℝ) ^ r * v| ≤ 1 := by
            rw [← mul_sub, abs_mul, abs_of_pos hbr]
            have := mul_le_mul_of_nonneg_left huv hbr.le
            field_simp [hbr.ne'] at this; linarith
          rcases abs_le.1 hdiff with ⟨hl, hr⟩
          have h1 : (iu : ℝ) - 2 < (iv : ℝ) := by
            linarith [Int.floor_le ((b : ℝ) ^ r * u), Int.sub_one_lt_floor ((b : ℝ) ^ r * v)]
          have h2 : (iv : ℝ) < (iu : ℝ) + 2 := by
            linarith [Int.floor_le ((b : ℝ) ^ r * v), Int.sub_one_lt_floor ((b : ℝ) ^ r * u)]
          have h1z : iu - 1 ≤ iv := by
            have : iu - 2 < iv := by exact_mod_cast h1
            omega
          have h2z : iv ≤ iu + 1 := by
            have : iv < iu + 2 := by exact_mod_cast h2
            omega
          refine ⟨iv - iu, ?_, ?_, ?_⟩
          · simp only [nbr, Finset.mem_insert, Finset.mem_singleton]; omega
          · rw [show iu + (iv - iu) = iv by omega]
            have := Int.floor_le ((b : ℝ) ^ r * v)
            field_simp [hbr.ne']; linarith
          · rw [show iu + (iv - iu) = iv by omega]
            have := Int.sub_one_lt_floor ((b : ℝ) ^ r * v)
            field_simp [hbr.ne']; linarith
        rcases hpick (ratCodeToReal q.1) (f t).1 hd1 with ⟨di, hdi, hx1⟩
        rcases hpick (ratCodeToReal q.2) (f t).2 hd2 with ⟨dj, hdj, hx2⟩
        exact Set.mem_biUnion hqS (Set.mem_biUnion hdi (Set.mem_biUnion hdj ⟨hx1, hx2⟩))
      have ham_le : (a : ℝ) ^ m ≤ (b : ℝ) ^ ((2 - ε) * (r : ℝ)) := by
        have hm_r : (m : ℝ) ≤ (2 - ε) * (r : ℝ) * γ :=
          Nat.floor_le (by
            have hε1 : ε ≤ 1 := by
              dsimp only [ε]
              exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
            exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg r)) hγ_pos.le)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
          Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.2 ?_
        have hla : Real.log (a : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < a by omega))).ne'
        have hlap : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
        have := mul_le_mul_of_nonneg_right hm_r hlap.le
        dsimp only [γ] at this
        field_simp [hla] at this ⊢; linarith
      have hcard_r : (S.card : ℝ) ≤ (b : ℝ) ^ ((2 - ε) * (r : ℝ)) :=
        (show (S.card : ℝ) ≤ (a : ℝ) ^ m by exact_mod_cast hScard).trans ham_le
      calc unitLeb {t : ℝ | kolmBall a b U r (f t) < (m : ℕ∞)}
          ≤ ∑ q ∈ S, ∑ di ∈ nbr, ∑ dj ∈ nbr,
              unitLeb {t : ℝ | f t ∈ closedSq _ _ ((b : ℝ) ^ r)⁻¹} :=
            (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun _ _ => (measure_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _)))
        _ ≤ ∑ _q ∈ S, ∑ _di ∈ nbr, ∑ _dj ∈ nbr,
              ENNReal.ofReal (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                ((b : ℝ) ^ r)⁻¹ ^ 2) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => occ_base_sq_le hC hdy hb hr1 _ _
        _ = (S.card : ℝ≥0∞) * 9 * ENNReal.ofReal (16 * C *
              ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 * ((b : ℝ) ^ r)⁻¹ ^ 2) := by
            simp [Finset.sum_const, nbr]; ring
        _ ≤ ENNReal.ofReal ((b : ℝ) ^ ((2 - ε) * (r : ℝ)) * 9 *
              (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                ((b : ℝ) ^ r)⁻¹ ^ 2)) := by
            rw [← ENNReal.ofReal_natCast S.card, show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_r (by norm_num))
                (by positivity))
        _ ≤ ENNReal.ofReal (9 * 16 * C * (max (Real.log b / Real.log 2) 1) ^ 2 *
              (((r : ℝ) + 1) ^ 2 * ((b : ℝ) ^ (-ε)) ^ r)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_eq : (b : ℝ) ^ ((2 - ε) * (r : ℝ)) * ((b : ℝ) ^ r)⁻¹ ^ 2 =
                ((b : ℝ) ^ (-ε)) ^ r := by
              have hbp : (0 : ℝ) < (b : ℝ) := by positivity
              rw [← Real.rpow_natCast ((b : ℝ) ^ (-ε)) r, ← Real.rpow_mul hbp.le,
                inv_pow, ← pow_mul, ← Real.rpow_natCast (b : ℝ) (r * 2),
                ← Real.rpow_neg hbp.le, ← Real.rpow_add hbp]
              congr 1; push_cast; ring
            have hlin : (r : ℝ) * (Real.log b / Real.log 2) + 1 ≤
                max (Real.log b / Real.log 2) 1 * ((r : ℝ) + 1) := by
              nlinarith [le_max_left (Real.log b / Real.log 2) 1,
                le_max_right (Real.log b / Real.log 2) 1, Nat.cast_nonneg (α := ℝ) r]
            have hsq := pow_le_pow_left₀ (by
              have : 0 ≤ Real.log b / Real.log 2 := div_nonneg
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega)))
                (Real.log_pos (by norm_num)).le
              positivity) hlin 2
            rw [mul_pow] at hsq
            calc (b : ℝ) ^ ((2 - ε) * (r : ℝ)) * 9 *
                    (16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                      ((b : ℝ) ^ r)⁻¹ ^ 2)
                = 9 * 16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                    ((b : ℝ) ^ ((2 - ε) * (r : ℝ)) * ((b : ℝ) ^ r)⁻¹ ^ 2) := by ring
              _ = 9 * 16 * C * ((r : ℝ) * (Real.log b / Real.log 2) + 1) ^ 2 *
                    ((b : ℝ) ^ (-ε)) ^ r := by rw [hpow_eq]
              _ ≤ 9 * 16 * C * ((max (Real.log b / Real.log 2) 1) ^ 2 * ((r : ℝ) + 1) ^ 2) *
                    ((b : ℝ) ^ (-ε)) ^ r :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
              _ = _ := by ring
  have hα_lt1 : (b : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < b by omega)) (by linarith)
  have hsum : ∑' r : ℕ, unitLeb (bad r) ≠ ⊤ := by
    have hs := (summable_poly_mul_geom (by positivity) hα_lt1).mul_left
      (9 * 16 * C * (max (Real.log b / Real.log 2) 1) ^ 2)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem_of_tsum_ne_top hsum] with t ht
  filter_upwards [ht, eventually_ge_atTop 1] with r hnr hr1
  simp only [bad, Nat.ne_of_gt hr1, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at hnr
  cases hk_eq : kolmBall a b U r (f t) with
  | top => exact Or.inr rfl
  | coe n =>
    left
    rw [hk_eq] at hnr
    have hnm : Nat.floor ((2 - ε) * (r : ℝ) * γ) ≤ n := by exact_mod_cast hnr
    have := (Nat.lt_floor_add_one ((2 - ε) * (r : ℝ) * γ)).le
    have hnr' : (Nat.floor ((2 - ε) * (r : ℝ) * γ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    rw [ENat.toNat_natCast]; linarith

private lemma tendsto_of_enc_bounds {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (g : ℕ → ℕ∞) (_hfin : ∀ r, g r ≠ ⊤)
    (hlow : ∀ k : ℕ, ∀ᶠ r : ℕ in atTop,
      (2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * (Real.log b / Real.log a) - 1 ≤ ((g r).toNat : ℝ))
    (hup : ∃ K : ℝ, ∀ r : ℕ, 1 ≤ r →
      ((g r).toNat : ℝ) ≤ 2 * (r : ℝ) * (Real.log b / Real.log a) +
        K * Real.log ((r : ℝ) + 2) + K) :
    Tendsto (fun r : ℕ => ((g r).toNat : ℝ) / ((r : ℝ) * (Real.log b / Real.log a)))
      atTop (nhds 2) := by
  let γ : ℝ := Real.log b / Real.log a
  have hγ : 0 < γ := div_pos (Real.log_pos (by exact_mod_cast (show 1 < b by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hke : 1 / ((k : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hlow k)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / (ε * γ))
  obtain ⟨K, hK⟩ := hup
  let K' : ℝ := max K 1
  have hK' : 0 < K' := by positivity
  have htlog : Tendsto (fun r : ℕ => K' * (Real.log ((r : ℝ) + 2) / (r : ℝ)) / γ +
      K' / ((r : ℝ) * γ)) atTop (nhds 0) := by
    have h1 := ((real_log_div_id_tendsto_zero.const_mul K').div_const γ)
    have h2 : Tendsto (fun r : ℕ => K' / ((r : ℝ) * γ)) atTop (nhds 0) := by
      have : (fun r : ℕ => K' / ((r : ℝ) * γ)) = fun r : ℕ => (K' / γ) * ((r : ℝ))⁻¹ := by
        ext r; ring
      rw [this]
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K' / γ)
    simpa using h1.add h2
  obtain ⟨N3, hN3⟩ := eventually_atTop.1 (htlog.eventually (Iio_mem_nhds hε))
  refine ⟨max (max N1 N2) (max N3 1), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) (le_of_max_le_right hr)
  have hrN1 : N1 ≤ r := le_trans (le_max_left _ _) (le_of_max_le_left hr)
  have hrN2 : N2 ≤ r := le_trans (le_max_right _ _) (le_of_max_le_left hr)
  have hrN3 : N3 ≤ r := le_trans (le_max_left _ _) (le_of_max_le_right hr)
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hrg : 0 < (r : ℝ) * γ := mul_pos hrp hγ
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hl := hN1 r hrN1
    have hd := div_le_div_of_nonneg_right hl hrg.le
    have h1rg : 1 / ((r : ℝ) * γ) < ε / 2 := by
      have : (N2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrN2
      have : 2 / (ε * γ) < (r : ℝ) := lt_of_lt_of_le hN2 this
      have : 2 < (r : ℝ) * (ε * γ) := (div_lt_iff₀ (mul_pos hε hγ)).1 this
      rw [div_lt_iff₀ hrg]; linarith
    have heq : ((2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * γ - 1) / ((r : ℝ) * γ) =
        2 - 1 / ((k : ℝ) + 1) - 1 / ((r : ℝ) * γ) := by
      field_simp [hrp.ne', hγ.ne']
    rw [heq] at hd; linarith
  · have hu := hK r hr1
    have hu' : ((g r).toNat : ℝ) ≤ 2 * (r : ℝ) * γ + K' * Real.log ((r : ℝ) + 2) + K' := by
      have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 2) := Real.log_nonneg (by linarith)
      nlinarith [le_max_left K 1]
    have hd := div_le_div_of_nonneg_right hu' hrg.le
    have heq : (2 * (r : ℝ) * γ + K' * Real.log ((r : ℝ) + 2) + K') / ((r : ℝ) * γ) =
        2 + (K' * (Real.log ((r : ℝ) + 2) / (r : ℝ)) / γ + K' / ((r : ℝ) * γ)) := by
      field_simp [hrp.ne', hγ.ne']; ring
    rw [heq] at hd
    have := hN3 r hrN3
    linarith

private lemma encSigned_floor_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (c0 : ℝ) (hc0 : 1 ≤ c0)
    (u : ℝ) (hu : |u| ≤ c0) (r : ℕ) (_hr : 1 ≤ r) :
    ((encSigned ha (intToSigned ⌊(b : ℝ) ^ r * u⌋)).length : ℝ) ≤
      (r : ℝ) * (Real.log b / Real.log a) +
        2 * (Real.log ((r : ℝ) + 2) / Real.log 2) +
        (Real.log (2 * c0) / Real.log a +
          2 * (Real.log (max (Real.log b / Real.log a) 1 +
            Real.log (2 * c0) / Real.log a + 2) / Real.log 2) + 5) := by
  let z : ℤ := ⌊(b : ℝ) ^ r * u⌋
  let n : ℕ := z.natAbs
  have h1 := encSigned_length_le ha (intToSigned z)
  have h1r : ((encSigned ha (intToSigned z)).length : ℝ) ≤
      (Nat.log a n : ℝ) + 2 * (Nat.log 2 (Nat.log a n + 1) : ℝ) + 5 := by
    have hsnd : (intToSigned z).2 = n := by
      dsimp only [intToSigned, n]; split_ifs <;> rfl
    rw [hsnd] at h1
    have hnat : (encSigned ha (intToSigned z)).length ≤
        Nat.log a n + 2 * Nat.log 2 (Nat.log a n + 1) + 5 := by omega
    exact_mod_cast hnat
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have hn_le : (n : ℝ) ≤ (2 * c0) * (b : ℝ) ^ r := by
    have hzr : (n : ℝ) = |(z : ℝ)| := by
      dsimp only [n]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hzr]
    have hfl1 := Int.floor_le ((b : ℝ) ^ r * u)
    have hfl2 := Int.sub_one_lt_floor ((b : ℝ) ^ r * u)
    have hbr1 : (1 : ℝ) ≤ (b : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
    rcases abs_le.1 hu with ⟨hul, hur⟩
    rw [abs_le]; constructor <;> nlinarith
  have hloga : (Nat.log a n : ℝ) ≤
      (r : ℝ) * (Real.log b / Real.log a) + Real.log (2 * c0) / Real.log a := by
    by_cases hn0 : n = 0
    · rw [hn0]; simp only [Nat.log_zero_right, Nat.cast_zero]
      exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by linarith)) hla.le)
    · have hnp : 1 ≤ n := Nat.pos_of_ne_zero hn0
      refine (nat_log_le_real_div ha hnp).trans ?_
      have hlm := Real.log_le_log (by positivity) hn_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlm
      rw [div_le_iff₀ hla]
      have : ((r : ℝ) * (Real.log b / Real.log a) + Real.log (2 * c0) / Real.log a) *
          Real.log a = (r : ℝ) * Real.log b + Real.log (2 * c0) := by
        field_simp [hla.ne']
      linarith
  let K0 : ℝ := max (Real.log b / Real.log a) 1 + Real.log (2 * c0) / Real.log a + 2
  have hK0_ge : 1 ≤ K0 := by
    have : 0 ≤ Real.log (2 * c0) / Real.log a :=
      div_nonneg (Real.log_nonneg (by linarith)) hla.le
    dsimp only [K0]; linarith [le_max_right (Real.log b / Real.log a) 1]
  have hlog2 : (Nat.log 2 (Nat.log a n + 1) : ℝ) ≤
      Real.log ((r : ℝ) + 2) / Real.log 2 + Real.log K0 / Real.log 2 := by
    refine (nat_log_le_real_div (by norm_num) (Nat.succ_pos _)).trans ?_
    have harg : ((Nat.log a n + 1 : ℕ) : ℝ) ≤ K0 * ((r : ℝ) + 2) := by
      push_cast
      have hrl : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      have hlc : 0 ≤ Real.log (2 * c0) / Real.log a :=
        div_nonneg (Real.log_nonneg (by linarith)) hla.le
      dsimp only [K0]
      nlinarith [le_max_left (Real.log b / Real.log a) 1,
        le_max_right (Real.log b / Real.log a) 1]
    have hlm := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity)] at hlm
    simp only [Nat.succ_eq_add_one, Nat.cast_ofNat] at hlm ⊢
    rw [div_le_iff₀ hl2]
    have : (Real.log ((r : ℝ) + 2) / Real.log 2 + Real.log K0 / Real.log 2) * Real.log 2 =
        Real.log ((r : ℝ) + 2) + Real.log K0 := by field_simp [hl2.ne']
    linarith
  linarith

-- 7. Assemble `solve_mo_474295`

private lemma exists_of_ae_unitLeb {P : ℝ → Prop} (h : ∀ᵐ t ∂unitLeb, P t) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, P t := by
  by_contra hall
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {t | ¬ P t} := fun t ht hp => hall ⟨t, ht, hp⟩
  have h0 : unitLeb {t | ¬ P t} = 0 := ae_iff.1 h
  have h1 : unitLeb (Set.Icc (0 : ℝ) 1) ≤ 0 := h0 ▸ measure_mono hsub
  have hu : unitLeb (Set.Icc (0 : ℝ) 1) = 1 := by simp [unitLeb]
  rw [hu] at h1
  exact not_lt.2 h1 zero_lt_one

private lemma solve_mo_474295.{u} :
    (∀ q : ℚ, ∃ c : RatCode, ratCodeToReal c = (q : ℝ)) ∧
    (∀ {α : Type} [Primcodable α] (a : ℕ), 2 ≤ a → ∀ (A : Set ℕ),
      (∃ U : List (Fin a) →. α, IsOptimalPlainOracle a A U) ∧
      (∃ U : List (Fin a) →. α, IsOptimalPrefixOracle a A U)) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ × ℝ),
      IsBrownian2D B P →
      ∀ᵐ ω ∂P,
        ∀ (A : Set ℕ) (a b : ℕ), 2 ≤ a → 2 ≤ b →
          (∀ U : List (Fin a) →. (Bool × ℕ) × (Bool × ℕ),
            (IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) →
            (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
              (∀ r : ℕ, kolmTrunc a b U r (B t.toNNReal ω) ≠ ⊤) ∧
              Tendsto (fun r : ℕ =>
                ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
              liminf (fun r : ℕ =>
                ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2) ∧
            (a = b → ∃ x ∈ Set.range (fun t : ℝ≥0 => B t ω),
              Tendsto (fun r : ℕ => ((kolmTrunc a b U r x).toNat : ℝ) / (r : ℝ)) atTop (nhds 2) ∧
              liminf (fun r : ℕ => ((kolmTrunc a b U r x).toNat : ℝ) / (r : ℝ)) atTop = 2)) ∧
          (∀ U : List (Fin a) →. RatCode × RatCode,
            (IsOptimalPlainOracle a A U ∨ IsOptimalPrefixOracle a A U) →
            (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
              (∀ r : ℕ, kolmBall a b U r (B t.toNNReal ω) ≠ ⊤) ∧
              Tendsto (fun r : ℕ =>
                ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
              liminf (fun r : ℕ =>
                ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
                  ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2) ∧
            (a = b → ∃ x ∈ Set.range (fun t : ℝ≥0 => B t ω),
              Tendsto (fun r : ℕ => ((kolmBall a b U r x).toNat : ℝ) / (r : ℝ)) atTop (nhds 2) ∧
              liminf (fun r : ℕ => ((kolmBall a b U r x).toNat : ℝ) / (r : ℝ)) atTop = 2))) := by
  refine ⟨ratCodeToReal_surj_rat, ?_, ?_⟩
  · intro α _ a ha A
    exact ⟨exists_optimal_plain_oracle ha A, exists_optimal_prefix_oracle ha A⟩
  · intro Ω _ P B hB
    filter_upwards [brownian2D_ae_uniform_dyadic_occ hB, hB.1.cont, hB.2.1.cont]
      with ω ⟨C, hC, hdy⟩ hc1 hc2
    have hdy' : ∀ m : ℕ, 1 ≤ m → ∀ i j : ℤ,
        unitLeb {t : ℝ | B t.toNNReal ω ∈ dyadicSq m i j} ≤
          ENNReal.ofReal (C * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m)⁻¹ ^ 2) := hdy
    intro A a b ha hb
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
    have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
    constructor
    · intro U hU
      obtain ⟨cU, hcU⟩ := kolmTrunc_upper_of_optimal ha hb hU
      have hlow := deterministic_lower_trunc hC hdy' ha hb U
      have hae_t : ∀ᵐ t ∂unitLeb,
          (∀ r : ℕ, kolmTrunc a b U r (B t.toNNReal ω) ≠ ⊤) ∧
          Tendsto (fun r : ℕ =>
            ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
              ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
          liminf (fun r : ℕ =>
            ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) /
              ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2 := by
        filter_upwards [hlow] with t htl
        have hfin : ∀ r : ℕ, kolmTrunc a b U r (B t.toNNReal ω) ≠ ⊤ := fun r =>
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hcU r (B t.toNNReal ω))
        have hlow' : ∀ k : ℕ, ∀ᶠ r : ℕ in atTop,
            (2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * (Real.log b / Real.log a) - 1 ≤
              ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) := fun k => by
          filter_upwards [htl k] with r hr
          rcases hr with h | h
          · linarith
          · exact absurd h (hfin r)
        let c0 : ℝ := max (max |(B t.toNNReal ω).1| |(B t.toNNReal ω).2|) 1
        have hc0 : 1 ≤ c0 := le_max_right _ _
        have hup : ∃ K : ℝ, ∀ r : ℕ, 1 ≤ r →
            ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) ≤
              2 * (r : ℝ) * (Real.log b / Real.log a) +
                K * Real.log ((r : ℝ) + 2) + K := by
          let B0 : ℝ := Real.log (2 * c0) / Real.log a +
            2 * (Real.log (max (Real.log b / Real.log a) 1 +
              Real.log (2 * c0) / Real.log a + 2) / Real.log 2) + 5
          refine ⟨max (4 / Real.log 2) (2 * B0 + (cU : ℝ)), fun r hr => ?_⟩
          have hkr : ((kolmTrunc a b U r (B t.toNNReal ω)).toNat : ℝ) ≤
              ((encSigned ha (intToSigned ⌊(b : ℝ) ^ r * (B t.toNNReal ω).1⌋)).length : ℝ) +
              ((encSigned ha (intToSigned ⌊(b : ℝ) ^ r * (B t.toNNReal ω).2⌋)).length : ℝ) +
              (cU : ℝ) := by
            have hle_n := ENat.toNat_le_of_le_natCast (hcU r (B t.toNNReal ω))
            exact_mod_cast hle_n
          have he1 := encSigned_floor_bound ha hb c0 hc0 (B t.toNNReal ω).1
            (le_trans (le_max_left _ _) (le_max_left _ _)) r hr
          have he2 := encSigned_floor_bound ha hb c0 hc0 (B t.toNNReal ω).2
            (le_trans (le_max_right _ _) (le_max_left _ _)) r hr
          have hln_nn : 0 ≤ Real.log ((r : ℝ) + 2) := Real.log_nonneg (by
            have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith)
          have h4 : 4 / Real.log 2 ≤ max (4 / Real.log 2) (2 * B0 + (cU : ℝ)) := le_max_left _ _
          have h2b : 2 * B0 + (cU : ℝ) ≤ max (4 / Real.log 2) (2 * B0 + (cU : ℝ)) :=
            le_max_right _ _
          have hmul : 4 * (Real.log ((r : ℝ) + 2) / Real.log 2) ≤
              max (4 / Real.log 2) (2 * B0 + (cU : ℝ)) * Real.log ((r : ℝ) + 2) := by
            rw [show 4 * (Real.log ((r : ℝ) + 2) / Real.log 2) =
              (4 / Real.log 2) * Real.log ((r : ℝ) + 2) by ring]
            exact mul_le_mul_of_nonneg_right h4 hln_nn
          linarith
        have htend := tendsto_of_enc_bounds ha hb _ hfin hlow' hup
        exact ⟨hfin, htend, htend.liminf_eq⟩
      refine ⟨hae_t, fun hab => ?_⟩
      subst hab
      obtain ⟨t, _, _, htend, hli⟩ := exists_of_ae_unitLeb hae_t
      have hdiv1 : Real.log (a : ℝ) / Real.log (a : ℝ) = 1 := div_self hla.ne'
      simp only [hdiv1, mul_one] at htend hli
      exact ⟨B t.toNNReal ω, ⟨t.toNNReal, rfl⟩, htend, hli⟩
    · intro U hU
      obtain ⟨cU, hcU⟩ := kolmBall_upper_of_optimal ha hb hU
      have hlow := deterministic_lower_ball hC hdy' ha hb U
      have hae_t : ∀ᵐ t ∂unitLeb,
          (∀ r : ℕ, kolmBall a b U r (B t.toNNReal ω) ≠ ⊤) ∧
          Tendsto (fun r : ℕ =>
            ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
              ((r : ℝ) * (Real.log b / Real.log a))) atTop (nhds 2) ∧
          liminf (fun r : ℕ =>
            ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) /
              ((r : ℝ) * (Real.log b / Real.log a))) atTop = 2 := by
        filter_upwards [hlow] with t htl
        have hfin : ∀ r : ℕ, kolmBall a b U r (B t.toNNReal ω) ≠ ⊤ := fun r =>
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hcU r (B t.toNNReal ω))
        have hlow' : ∀ k : ℕ, ∀ᶠ r : ℕ in atTop,
            (2 - 1 / ((k : ℝ) + 1)) * (r : ℝ) * (Real.log b / Real.log a) - 1 ≤
              ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) := fun k => by
          filter_upwards [htl k] with r hr
          rcases hr with h | h
          · exact h
          · exact absurd h (hfin r)
        let c0 : ℝ := max (max |(B t.toNNReal ω).1| |(B t.toNNReal ω).2|) 1
        have hc0 : 1 ≤ c0 := le_max_right _ _
        have hup : ∃ K : ℝ, ∀ r : ℕ, 1 ≤ r →
            ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) ≤
              2 * (r : ℝ) * (Real.log b / Real.log a) +
                K * Real.log ((r : ℝ) + 2) + K := by
          let B0 : ℝ := Real.log (2 * c0) / Real.log a +
            2 * (Real.log (max (Real.log b / Real.log a) 1 +
              Real.log (2 * c0) / Real.log a + 2) / Real.log 2) + 5
          let K1 : ℝ := max (6 / Real.log 2)
            (2 * (Real.log b / Real.log a) + 2 * B0 + (cU : ℝ) + 3 + 6 * (Real.log 2 / Real.log 2))
          refine ⟨K1, fun r hr => ?_⟩
          have hkr : ((kolmBall a b U r (B t.toNNReal ω)).toNat : ℝ) ≤
              ((selfDelimNat ha (r + 1)).length : ℝ) +
              ((encSigned ha (intToSigned ⌊(b : ℝ) ^ (r + 1) * (B t.toNNReal ω).1⌋)).length : ℝ) +
              ((encSigned ha (intToSigned ⌊(b : ℝ) ^ (r + 1) * (B t.toNNReal ω).2⌋)).length : ℝ) +
              (cU : ℝ) := by
            have hle_n := ENat.toNat_le_of_le_natCast (hcU r (B t.toNNReal ω))
            exact_mod_cast hle_n
          have hsd : ((selfDelimNat ha (r + 1)).length : ℝ) ≤
              2 * (Real.log ((r : ℝ) + 2) / Real.log 2) + 3 := by
            have hb_len := binDigits_length_le ha (r + 1)
            have hsd_n : (selfDelimNat ha (r + 1)).length ≤ 2 * Nat.log 2 (r + 1) + 3 := by
              simp only [selfDelimNat, unaryCode, List.length_append, List.length_replicate,
                List.length_cons, List.length_nil]; omega
            have hl := nat_log_le_real_div (a := 2) (by norm_num) (Nat.succ_pos r)
            have hlm : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log ((r : ℝ) + 2) :=
              Real.log_le_log (by positivity) (by push_cast; linarith)
            have hsd_r : ((selfDelimNat ha (r + 1)).length : ℝ) ≤
                2 * (Nat.log 2 (r + 1) : ℝ) + 3 := by exact_mod_cast hsd_n
            have := div_le_div_of_nonneg_right hlm hl2.le
            linarith
          have he1 := encSigned_floor_bound ha hb c0 hc0 (B t.toNNReal ω).1
            (le_trans (le_max_left _ _) (le_max_left _ _)) (r + 1) (by omega)
          have he2 := encSigned_floor_bound ha hb c0 hc0 (B t.toNNReal ω).2
            (le_trans (le_max_right _ _) (le_max_left _ _)) (r + 1) (by omega)
          have hlog_shift : Real.log (((r + 1 : ℕ) : ℝ) + 2) ≤
              Real.log ((r : ℝ) + 2) + Real.log 2 := by
            rw [← Real.log_mul (by positivity) (by norm_num)]
            refine Real.log_le_log (by positivity) ?_
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            push_cast; linarith
          have hln_nn : 0 ≤ Real.log ((r : ℝ) + 2) := Real.log_nonneg (by
            have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            linarith)
          have h6 : 6 / Real.log 2 ≤ K1 := le_max_left _ _
          have hconst : 2 * (Real.log b / Real.log a) + 2 * B0 + (cU : ℝ) + 3 +
              6 * (Real.log 2 / Real.log 2) ≤ K1 := le_max_right _ _
          have hmul : 6 * (Real.log ((r : ℝ) + 2) / Real.log 2) ≤
              K1 * Real.log ((r : ℝ) + 2) := by
            rw [show 6 * (Real.log ((r : ℝ) + 2) / Real.log 2) =
              (6 / Real.log 2) * Real.log ((r : ℝ) + 2) by ring]
            exact mul_le_mul_of_nonneg_right h6 hln_nn
          have hls : Real.log (((r + 1 : ℕ) : ℝ) + 2) / Real.log 2 ≤
              Real.log ((r : ℝ) + 2) / Real.log 2 + Real.log 2 / Real.log 2 := by
            rw [← add_div]; exact div_le_div_of_nonneg_right hlog_shift hl2.le
          dsimp only [B0] at hconst
          push_cast at he1 he2 hls ⊢
          have h46 : 4 * (Real.log 2 / Real.log 2) ≤ 6 * (Real.log 2 / Real.log 2) := by
            have : 0 ≤ Real.log 2 / Real.log 2 := by positivity
            linarith
          linarith
        have htend := tendsto_of_enc_bounds ha hb _ hfin hlow' hup
        exact ⟨hfin, htend, htend.liminf_eq⟩
      refine ⟨hae_t, fun hab => ?_⟩
      subst hab
      obtain ⟨t, _, _, htend, hli⟩ := exists_of_ae_unitLeb hae_t
      have hdiv1 : Real.log (a : ℝ) / Real.log (a : ℝ) = 1 := div_self hla.ne'
      simp only [hdiv1, mul_one] at htend hli
      exact ⟨B t.toNNReal ω, ⟨t.toNNReal, rfl⟩, htend, hli⟩

end ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_474295.main :=
  solve_mo_474295.{0}
