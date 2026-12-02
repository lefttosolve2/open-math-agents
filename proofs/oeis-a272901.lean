import OMAStatements.S_oeis_a272901
import Mathlib

/-!
# The first zero of A272901 is at index 151

Question by Vladimir Shevelev and Peter J. C. Moses. LeftToSolve statement by Sudharsan
Rajendiran. Proof by @NOELOO6. Source: https://oeis.org/A272901

A weak divisor record missing the prime 13 has just eight possible prime factors and
bounded exponents. The finite certificates include the initial ranks, all admissible
exponent patterns, and a smaller comparison integer for each excluded neighbor.
-/

namespace A272901Certificate



def tau (n : ℕ) : ℕ := n.divisors.card
def w1 (n : ℕ) : Prop := 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → tau k ≤ tau n

theorem w2 {n : ℕ} (hn : 0 < n) : 0 < tau n := by
  apply Finset.card_pos.mpr
  exact ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

theorem w3 {p u : ℕ} (hp : p.Prime) (hu : p.Coprime u) (e : ℕ) :
    tau (p^e*u) = (e+1)*tau u := by
  change (p^e*u).divisors.card = (e+1)*u.divisors.card
  rw [(hu.pow_left e).card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp]

theorem w4 {p u : ℕ} (hp : p.Prime) (hu : 0<u) :
    tau u < tau (p*u) ∧ tau (p*u) ≤ 2*tau u := by
  let e := u.factorization p
  let v := u / p^e
  have hu' : p^e*v = u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hv : 0<v := Nat.ordCompl_pos p hu.ne'
  have hcop : p.Coprime v := Nat.coprime_ordCompl hp hu.ne'
  have h1 : tau u = (e+1)*tau v := hu' ▸ w3 hp hcop e
  have h2 : tau (p*u) = (e+2)*tau v := by
    calc
      tau (p*u) = tau (p^(e+1)*v) := by rw [← hu',pow_succ']; congr 1; ring
      _ = _ := w3 hp hcop (e+1)
  rw [h1,h2]
  have ht := w2 hv
  constructor <;> nlinarith [Nat.zero_le (e*tau v)]

/-- If the odd prime p is missing, a record cannot have a prime factor larger than 2p. -/
theorem w5 {n p q : ℕ} (hn : w1 n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnp : ¬p ∣ n) (hq : q.Prime) (hqn : q ∣ n) : q ≤ 2*p := by
  by_contra! big
  obtain ⟨u,hu⟩ := hqn
  have un : u ∣ n := hu ▸ dvd_mul_left u q
  have up : 0<u := by
    by_contra! hz
    have h0 : u=0 := by omega
    rw [h0, Nat.mul_zero] at hu
    have hpos := hn.1
    omega
  have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun d => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
  have hcop : p.Coprime (2*u) := h2.mul_right (hp.coprime_iff_not_dvd.mpr (fun d => hnp (d.trans un)))
  have hval : tau (p*(2*u)) = 2*tau (2*u) := by simpa using w3 hp hcop 1
  have hsmall : p*(2*u) < n := by rw [hu]; nlinarith [Nat.mul_lt_mul_of_pos_right big up]
  have upper := hn.2 _ (show 0 < p*(2*u) by have := hp.pos; positivity) hsmall
  rw [hval,hu] at upper
  have hqv := (w4 hq up).2
  have h2v := (w4 Nat.prime_two up).1
  omega

/-- Trading t copies of q for a missing prime bounds the exponent of q in a record. -/
theorem w6 {n p q t : ℕ} (hn : w1 n) (hp : p.Prime) (hnp : ¬p ∣ n)
    (hq : q.Prime) (hlt : p < q^t) : n.factorization q < 2*t := by
  by_contra! big
  let e := n.factorization q
  let u := n / q^e
  let a := e-t
  have eqe : e = a+t := by dsimp [a,e]; omega
  have up : 0<u := Nat.ordCompl_pos q (by have := hn.1; omega)
  have hcop : q.Coprime u := Nat.coprime_ordCompl hq (by have := hn.1; omega)
  have he : q^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hx : (q^a*u)*q^t = n := by
    calc (q^a*u)*q^t = q^(a+t)*u := by rw [pow_add]; ring
         _ = _ := eqe ▸ he
  have hdiv : q^a*u ∣ n := hx ▸ dvd_mul_right (q^a*u) (q^t)
  have hc : p.Coprime (q^a*u) := hp.coprime_iff_not_dvd.mpr (fun d => hnp (d.trans hdiv))
  have hsmall : p*(q^a*u) < n := by
    rw [← hx, mul_comm p]
    exact Nat.mul_lt_mul_of_pos_left hlt (by have := hq.pos; positivity)
  have hr := hn.2 _ (show 0 < p*(q^a*u) by have := hq.pos; have := hp.pos; positivity) hsmall
  have h1 : tau (p*(q^a*u)) = 2*((a+1)*tau u) := by
    simpa [w3 hq hcop a] using w3 hp hc 1
  have h2 : tau n = (e+1)*tau u := he ▸ w3 hq hcop e
  rw [h1,h2, ← Nat.mul_assoc] at hr
  have hcmp := Nat.le_of_mul_le_mul_right hr (w2 up)
  dsimp [a,e] at hcmp
  omega




/-- The exponent choices prove the integer and divisor count simultaneously. -/
inductive w7 : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | nil : w7 [] 1 1
  | cons {p maxE e n d : ℕ} {ps} (he : e ≤ maxE) (h : w7 ps n d) :
      w7 ((p,maxE)::ps) (p^e*n) ((e+1)*d)

theorem w8 (ps : List (ℕ × ℕ)) (n : ℕ) (hn : 0 < n)
    (primes : ∀ s ∈ ps, Nat.Prime s.1)
    (cover : ∀ q ∈ n.primeFactors, q ∈ ps.map Prod.fst)
    (bounds : ∀ s ∈ ps, n.factorization s.1 ≤ s.2) : w7 ps n (tau n) := by
  induction ps generalizing n with
  | nil =>
    have hf : n.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
      simpa using cover q hq
    have he := Nat.primeFactors_eq_empty.mp hf
    have : n = 1 := by omega
    subst n
    simpa [tau] using w7.nil
  | cons s ss ih =>
    obtain ⟨p,cap⟩ := s
    have hp : p.Prime := primes (p,cap) (by simp)
    let e := n.factorization p
    let v := n / p^e
    have eqn : p^e*v=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hv : 0<v := Nat.ordCompl_pos p hn.ne'
    have hd : v∣n := Nat.ordCompl_dvd n p
    have hc : p.Coprime v := Nat.coprime_ordCompl hp hn.ne'
    have cover' (q : ℕ) (hq : q ∈ v.primeFactors) : q ∈ ss.map Prod.fst := by
      have orig := cover q (Nat.primeFactors_mono hd hn.ne' hq)
      have ne : q ≠ p := by
        intro eq
        subst q
        exact (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors hq)
      simpa [ne] using orig
    have facle : v.factorization ≤ n.factorization :=
      (Nat.factorization_le_iff_dvd hv.ne' hn.ne').2 hd
    have rest := ih v hv (fun t ht => primes t (List.mem_cons_of_mem _ ht)) cover'
      (fun t ht => (facle t.1).trans (bounds t (List.mem_cons_of_mem _ ht)))
    have repr := w7.cons (p := p) (bounds (p,cap) (by simp)) rest
    rw [← eqn]
    rw [w3 hp hc e]
    exact repr

/-- Visit exponent vectors. A zero cutoff allows all products. -/
def w9 (limit : ℕ) (test : ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], u, d => test u d
  | (p,maxE)::ps, u, d => (List.range (maxE+1)).all fun e =>
      let v := u*p^e
      if limit=0 ∨ v≤limit then w9 limit test ps v (d*(e+1)) else true

theorem w10 {limit : ℕ} {test : ℕ → ℕ → Bool} {ps n d}
    (rep : w7 ps n d) (u w : ℕ) (hu : 0<u) (positive : 0<n)
    (hlim : limit=0 ∨ u*n≤limit) (checked : w9 limit test ps u w=true) :
    test (u*n) (w*d) = true := by
  induction rep generalizing u w with
  | nil => simpa [w9] using checked
  | @cons p cap e n d ps he rest ih =>
    have hn : 0<n := by
      by_cases hn0 : n=0
      · rw [hn0, Nat.mul_zero] at positive
        exact ((Nat.lt_irrefl 0) positive).elim
      · exact Nat.pos_of_ne_zero hn0
    have hq : 0<p^e := by
      by_cases hzero : p^e=0
      · rw [hzero, Nat.zero_mul] at positive
        exact ((Nat.lt_irrefl 0) positive).elim
      · exact Nat.pos_of_ne_zero hzero
    have hl : limit=0 ∨ u*p^e≤limit := by
      rcases hlim with h|h
      · exact Or.inl h
      · apply Or.inr
        exact (Nat.le_mul_of_pos_right _ hn).trans (by simpa [Nat.mul_assoc] using h)
    have hh := List.all_eq_true.mp checked e (List.mem_range.mpr (by omega))
    simp only [if_pos hl] at hh
    have rr := ih (u*p^e) (w*(e+1)) (Nat.mul_pos hu hq) hn
      (by simpa [Nat.mul_assoc] using hlim) hh
    simpa [Nat.mul_assoc] using rr

theorem w11 {limit : ℕ} {test : ℕ → ℕ → Bool} {ps n d}
    (rep : w7 ps n d) (hn : 0<n) (hl : limit=0 ∨ n≤limit)
    (checked : w9 limit test ps 1 1 = true) : test n d = true := by
  simpa using w10 rep 1 1 (by decide) hn (by simpa using hl) checked

/-- A compact certificate for the divisor count of an explicitly w12 integer. -/
def w12 : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (1,1)
  | (p,e)::ps => let v := w12 ps; (p^e*v.1,(e+1)*v.2)

/-- Check trial divisors in blocks to keep kernel reduction shallow for eight-digit primes. -/
def w13 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt / 64 + 1)).all fun block =>
    (List.range 64).all fun i =>
      let d := 64 * block + i
      decide (d < 2 ∨ p.sqrt < d ∨ p % d ≠ 0)

theorem w14 {p : ℕ} (h : w13 p = true) : p.Prime := by
  simp only [w13, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp,checks⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
  intro d hd hu hm
  have base := List.all_eq_true.mp checks (d/64) (List.mem_range.mpr (by omega))
  have part := of_decide_eq_true (List.all_eq_true.mp base (d%64) (List.mem_range.mpr (by omega)))
  have heq : 64 * (d/64) + d%64 = d := by omega
  change 64*(d/64)+d%64 < 2 ∨ p.sqrt < 64*(d/64)+d%64 ∨ p%(64*(d/64)+d%64) ≠ 0 at part
  rw [heq] at part
  have hdvd := Nat.mod_eq_zero_of_dvd hm
  omega

def w15 : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::ps => (w13 p && decide (p.Coprime (w12 ps).1)) && w15 ps

theorem w16 {ps} (ok : w15 ps = true) :
    0 < (w12 ps).1 ∧ tau (w12 ps).1 = (w12 ps).2 := by
  induction ps with
  | nil => decide
  | cons head ps ih =>
    obtain ⟨p,e⟩ := head
    simp only [w15, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hp := w14 ok.1.1
    have hc := ok.1.2
    obtain ⟨hpos,heq⟩ := ih ok.2
    simp only [w12]
    exact ⟨Nat.mul_pos (pow_pos hp.pos _) hpos,
      (w3 hp hc e).trans (congrArg ((e+1)*·) heq)⟩

/-- Comparison tree. Each node stores an explicit positive integer and its divisor count. -/
inductive w17 where
  | empty
  | node (row : ℕ × ℕ) (left right : w17)
deriving Inhabited

def w17.rows : w17 → List (ℕ × ℕ)
  | .empty => []
  | .node a l r => a :: (l.rows ++ r.rows)

/-- Accept an exact row or exhibit a smaller integer with a strictly greater divisor count. -/
def w17.test : w17 → ℕ → ℕ → Bool
  | .empty, _, _ => false
  | .node (x,v) l r, n, d =>
    if n=x then decide (d=v) else if n<x then l.test n d else if d<v then true else r.test n d

theorem w17.test_sound {t : w17} {n d : ℕ} (h : t.test n d=true) :
    (n,d) ∈ t.rows ∨ ∃ a ∈ t.rows, a.1<n ∧ d<a.2 := by
  induction t with
  | empty => simp [w17.test] at h
  | node row l r lh rh =>
    obtain ⟨x,v⟩ := row
    simp only [w17.test] at h
    split_ifs at h with eq lt small
    · have ed := of_decide_eq_true h
      subst n; subst d
      simp [w17.rows]
    · rcases lh h with hit|⟨a,ha,ha1,ha2⟩
      · exact Or.inl (by simp [w17.rows,hit])
      · exact Or.inr ⟨a,by simp [w17.rows,ha],ha1,ha2⟩
    · exact Or.inr ⟨(x,v),by simp [w17.rows],by omega,small⟩
    · rcases rh h with hit|⟨a,ha,ha1,ha2⟩
      · exact Or.inl (by simp [w17.rows,hit])
      · exact Or.inr ⟨a,by simp [w17.rows,ha],ha1,ha2⟩

/-- A weak record accepted by a tree of genuine comparison rows must itself occur in the tree. -/
theorem w17.record_mem {t : w17} {n : ℕ} (hn : w1 n)
    (correct : ∀ a ∈ t.rows, 0<a.1 ∧ tau a.1=a.2) (h : t.test n (tau n) = true) :
    (n,tau n) ∈ t.rows := by
  rcases t.test_sound h with hit|⟨a,ha,hlt,hd⟩
  · exact hit
  · obtain ⟨hp,he⟩ := correct a ha
    have hh := hn.2 a.1 hp hlt
    omega

/-- A row carries a prime factorization for independent arithmetic verification. -/
inductive w18 where
  | empty
  | node (n d : ℕ) (factors : List (ℕ × ℕ)) (left right : w18)

def w18.table : w18 → w17
  | .empty => .empty
  | .node n d _ l r => .node (n,d) l.table r.table

def w18.valid : w18 → Bool
  | .empty => true
  | .node n d f l r => w15 f && decide (w12 f = (n,d)) && l.valid && r.valid

theorem w18.correct {s : w18} (ok : s.valid=true) :
    ∀ a ∈ s.table.rows, 0<a.1 ∧ tau a.1=a.2 := by
  induction s with
  | empty => simp [table,w17.rows]
  | node n d f l r ihl ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro a ha
    simp only [table, w17.rows, List.mem_cons, List.mem_append] at ha
    rcases ha with he|hl|hr
    · subst a
      have h := w16 ok.1.1.1
      rwa [ok.1.1.2] at h
    · exact ihl ok.1.2 a hl
    · exact ihr ok.2 a hr

/-- Either the row is exact, or its smaller integer has a strictly larger divisor count. -/
def w19 (a : ℕ × ℕ) (n d : ℕ) : Prop :=
  a = (n,d) ∨ a.1 < n ∧ d < a.2

theorem w17.representative {t : w17} {n d : ℕ} (ok : t.test n d = true) :
    ∃ a ∈ t.rows, w19 a n d := by
  rcases t.test_sound ok with h|⟨a,hm,hs⟩
  · exact ⟨(n,d),h,Or.inl rfl⟩
  · exact ⟨a,hm,Or.inr hs⟩

theorem w19.trans {a b : ℕ × ℕ} {n d : ℕ} (h : w19 a b.1 b.2)
    (g : w19 b n d) : w19 a n d := by
  rcases g with he|⟨hlt,hgt⟩
  · subst b; exact h
  · rcases h with he|⟨hle,hge⟩
    · rw [he]; exact Or.inr ⟨hlt,hgt⟩
    · exact Or.inr ⟨hle.trans hlt,hgt.trans hge⟩

def w20 (L : ℕ) (ps : List (ℕ × ℕ)) (t : w17) : Prop :=
  ∀ {n d}, w7 ps n d → n ≤ L → ∃ a ∈ t.rows, w19 a n d

def w21 : w17 := .node (1,1) .empty .empty

theorem w22 (L : ℕ) : w20 L [] w21 := by
  intro n d h _
  cases h
  exact ⟨(1,1),by decide,Or.inl rfl⟩

/-- Test each surviving row from the previous primes with each admissible new exponent. -/
def w23 (L p cap : ℕ) (old next : w17) : Bool :=
  old.rows.all fun a => (List.range (cap+1)).all fun e =>
    let n := p^e*a.1
    decide (L<n) || next.test n ((e+1)*a.2)

theorem w24 {L p cap : ℕ} {ps old next} (hp : 0<p) (prev : w20 L ps old)
    (ok : w23 L p cap old next = true) : w20 L ((p,cap)::ps) next := by
  intro n d rep bound
  cases rep with
  | @cons _ _ e u w _ he hrest =>
    have hpos : 0<p^e := pow_pos hp e
    have hule : u≤p^e*u := Nat.le_mul_of_pos_left _ hpos
    obtain ⟨a,ha,har⟩ := prev hrest (hule.trans bound)
    have scaled : w19 (p^e*a.1,(e+1)*a.2) (p^e*u) ((e+1)*w) := by
      rcases har with rfl|⟨hlt,hgt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Nat.mul_lt_mul_of_pos_left hlt hpos,Nat.mul_lt_mul_of_pos_left hgt (by omega)⟩
    have low : p^e*a.1≤L := by
      rcases scaled with heq|hs
      · exact (congrArg Prod.fst heq).le.trans bound
      · exact hs.1.le.trans bound
    have hv := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) e (List.mem_range.mpr (by omega))
    have ht : next.test (p^e*a.1) ((e+1)*a.2) = true := by
      simpa [Nat.not_lt_of_ge low] using hv
    obtain ⟨b,hb,hr⟩ := w17.representative ht
    exact ⟨b,hb,w19.trans (b := (p^e*a.1,(e+1)*a.2)) hr scaled⟩

theorem w25 {L ps n t} (h : w1 n) (v : w7 ps n (tau n)) (hl : n≤L)
    (c : w20 L ps t) (correct : ∀ a ∈ t.rows, 0<a.1 ∧ tau a.1=a.2) :
    (n,tau n) ∈ t.rows := by
  obtain ⟨a,ha,he|hs⟩ := c v hl
  · rwa [he] at ha
  · obtain ⟨hp,he⟩ := correct a ha
    have bad := h.2 _ hp hs.1
    rw [he] at bad
    exact ((Nat.not_lt_of_ge bad) hs.2).elim




def w26 : List (ℕ × ℕ) := [(2,7),(3,5),(5,3),(7,3),(11,3),(17,1),(19,1),(23,1)]
def w27 : List (ℕ × ℕ) := [(43,4),(41,4),(37,4),(31,5),(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)]

def w28 : w18 :=
  (.node 1884960 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(17,1)]
  (.node 4320 48 [(2,5),(3,3),(5,1)]
    (.node 240 20 [(2,4),(3,1),(5,1)]
      (.node 30 8 [(2,1),(3,1),(5,1)]
        (.node 8 4 [(2,3)]
          (.node 3 2 [(3,1)]
            (.node 2 2 [(2,1)]
              (.node 1 1 []
                .empty
                .empty)
              .empty)
            (.node 6 4 [(2,1),(3,1)]
              (.node 4 3 [(2,2)]
                .empty
                .empty)
              .empty))
          (.node 18 6 [(2,1),(3,2)]
            (.node 12 6 [(2,2),(3,1)]
              (.node 10 4 [(2,1),(5,1)]
                .empty
                .empty)
              .empty)
            (.node 24 8 [(2,3),(3,1)]
              (.node 20 6 [(2,2),(5,1)]
                .empty
                .empty)
              .empty)))
        (.node 90 12 [(2,1),(3,2),(5,1)]
          (.node 60 12 [(2,2),(3,1),(5,1)]
            (.node 48 10 [(2,4),(3,1)]
              (.node 36 9 [(2,2),(3,2)]
                .empty
                .empty)
              .empty)
            (.node 84 12 [(2,2),(3,1),(7,1)]
              (.node 72 12 [(2,3),(3,2)]
                .empty
                .empty)
              .empty))
          (.node 120 16 [(2,3),(3,1),(5,1)]
            (.node 108 12 [(2,2),(3,3)]
              (.node 96 12 [(2,5),(3,1)]
                .empty
                .empty)
              .empty)
            (.node 180 18 [(2,2),(3,2),(5,1)]
              (.node 168 16 [(2,3),(3,1),(7,1)]
                .empty
                .empty)
              .empty))))
      (.node 840 32 [(2,3),(3,1),(5,1),(7,1)]
        (.node 540 24 [(2,2),(3,3),(5,1)]
          (.node 420 24 [(2,2),(3,1),(5,1),(7,1)]
            (.node 360 24 [(2,3),(3,2),(5,1)]
              (.node 336 20 [(2,4),(3,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 504 24 [(2,3),(3,2),(7,1)]
              (.node 480 24 [(2,5),(3,1),(5,1)]
                .empty
                .empty)
              .empty))
          (.node 660 24 [(2,2),(3,1),(5,1),(11,1)]
            (.node 630 24 [(2,1),(3,2),(5,1),(7,1)]
              (.node 600 24 [(2,3),(3,1),(5,2)]
                .empty
                .empty)
              .empty)
            (.node 720 30 [(2,4),(3,2),(5,1)]
              (.node 672 24 [(2,5),(3,1),(7,1)]
                .empty
                .empty)
              .empty)))
        (.node 2520 48 [(2,3),(3,2),(5,1),(7,1)]
          (.node 1440 36 [(2,5),(3,2),(5,1)]
            (.node 1260 36 [(2,2),(3,2),(5,1),(7,1)]
              (.node 1080 32 [(2,3),(3,3),(5,1)]
                .empty
                .empty)
              .empty)
            (.node 2160 40 [(2,4),(3,3),(5,1)]
              (.node 1680 40 [(2,4),(3,1),(5,1),(7,1)]
                .empty
                .empty)
              .empty))
          (.node 3960 48 [(2,3),(3,2),(5,1),(11,1)]
            (.node 3780 48 [(2,2),(3,3),(5,1),(7,1)]
              (.node 3360 48 [(2,5),(3,1),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 4200 48 [(2,3),(3,1),(5,2),(7,1)]
              .empty
              .empty)))))
    (.node 110880 144 [(2,5),(3,2),(5,1),(7,1),(11,1)]
      (.node 27720 96 [(2,3),(3,2),(5,1),(7,1),(11,1)]
        (.node 12600 72 [(2,3),(3,2),(5,2),(7,1)]
          (.node 7560 64 [(2,3),(3,3),(5,1),(7,1)]
            (.node 5040 60 [(2,4),(3,2),(5,1),(7,1)]
              (.node 4620 48 [(2,2),(3,1),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 10080 72 [(2,5),(3,2),(5,1),(7,1)]
              (.node 9240 64 [(2,3),(3,1),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty))
          (.node 18480 80 [(2,4),(3,1),(5,1),(7,1),(11,1)]
            (.node 15120 80 [(2,4),(3,3),(5,1),(7,1)]
              (.node 13860 72 [(2,2),(3,2),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 25200 90 [(2,4),(3,2),(5,2),(7,1)]
              (.node 20160 84 [(2,6),(3,2),(5,1),(7,1)]
                .empty
                .empty)
              .empty)))
        (.node 42840 96 [(2,3),(3,2),(5,1),(7,1),(17,1)]
          (.node 37800 96 [(2,3),(3,3),(5,2),(7,1)]
            (.node 36960 96 [(2,5),(3,1),(5,1),(7,1),(11,1)]
              (.node 30240 96 [(2,5),(3,3),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 41580 96 [(2,2),(3,3),(5,1),(7,1),(11,1)]
              (.node 40320 96 [(2,7),(3,2),(5,1),(7,1)]
                .empty
                .empty)
              .empty))
          (.node 55440 120 [(2,4),(3,2),(5,1),(7,1),(11,1)]
            (.node 50400 108 [(2,5),(3,2),(5,2),(7,1)]
              (.node 45360 100 [(2,4),(3,4),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 83160 128 [(2,3),(3,3),(5,1),(7,1),(11,1)]
              (.node 75600 120 [(2,4),(3,3),(5,2),(7,1)]
                .empty
                .empty)
              .empty))))
      (.node 665280 224 [(2,6),(3,3),(5,1),(7,1),(11,1)]
        (.node 332640 192 [(2,5),(3,3),(5,1),(7,1),(11,1)]
          (.node 166320 160 [(2,4),(3,3),(5,1),(7,1),(11,1)]
            (.node 151200 144 [(2,5),(3,3),(5,2),(7,1)]
              (.node 138600 144 [(2,3),(3,2),(5,2),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 277200 180 [(2,4),(3,2),(5,2),(7,1),(11,1)]
              (.node 221760 168 [(2,6),(3,2),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty))
          (.node 471240 192 [(2,3),(3,2),(5,1),(7,1),(11,1),(17,1)]
            (.node 443520 192 [(2,7),(3,2),(5,1),(7,1),(11,1)]
              (.node 415800 192 [(2,3),(3,3),(5,2),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 554400 216 [(2,5),(3,2),(5,2),(7,1),(11,1)]
              (.node 498960 200 [(2,4),(3,4),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty)))
        (.node 1081080 256 [(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]
          (.node 942480 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(17,1)]
            (.node 831600 240 [(2,4),(3,3),(5,2),(7,1),(11,1)]
              (.node 720720 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 1053360 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(19,1)]
              (.node 997920 240 [(2,5),(3,4),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty))
          (.node 1441440 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1)]
            (.node 1413720 256 [(2,3),(3,3),(5,1),(7,1),(11,1),(17,1)]
              (.node 1330560 256 [(2,7),(3,3),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 1663200 288 [(2,5),(3,3),(5,2),(7,1),(11,1)]
              .empty
              .empty))))))
  (.node 5587021440 2048 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)]
    (.node 61261200 720 [(2,4),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1)]
      (.node 8648640 448 [(2,6),(3,3),(5,1),(7,1),(11,1),(13,1)]
        (.node 3603600 360 [(2,4),(3,2),(5,2),(7,1),(11,1),(13,1)]
          (.node 2827440 320 [(2,4),(3,3),(5,1),(7,1),(11,1),(17,1)]
            (.node 2162160 320 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1)]
              (.node 2106720 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 3326400 336 [(2,6),(3,3),(5,2),(7,1),(11,1)]
              (.node 2882880 336 [(2,6),(3,2),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty))
          (.node 6320160 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(19,1)]
            (.node 5654880 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(17,1)]
              (.node 4324320 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 7207200 432 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1)]
              (.node 6486480 400 [(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)))
        (.node 28274400 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(17,1)]
          (.node 14414400 504 [(2,6),(3,2),(5,2),(7,1),(11,1),(13,1)]
            (.node 14137200 480 [(2,4),(3,3),(5,2),(7,1),(11,1),(17,1)]
              (.node 10810800 480 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 21621600 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]
              (.node 17297280 512 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty))
          (.node 36756720 640 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
            (.node 32432400 600 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]
              (.node 31600800 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 56548800 672 [(2,6),(3,3),(5,2),(7,1),(11,1),(17,1)]
              (.node 43243200 672 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty))))
      (.node 698377680 1280 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)]
        (.node 183783600 960 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)]
          (.node 110270160 800 [(2,4),(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)]
            (.node 107442720 768 [(2,5),(3,3),(5,1),(7,1),(11,1),(17,1),(19,1)]
              (.node 73513440 768 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 147026880 896 [(2,6),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
              (.node 122522400 864 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1)]
                .empty
                .empty)
              .empty))
          (.node 367567200 1152 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)]
            (.node 294053760 1024 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
              (.node 245044800 1008 [(2,6),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 551350800 1200 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1)]
              (.node 537213600 1152 [(2,5),(3,3),(5,2),(7,1),(11,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty)))
        (.node 2205403200 1680 [(2,6),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1)]
          (.node 1102701600 1440 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1)]
            (.node 1074427200 1344 [(2,6),(3,3),(5,2),(7,1),(11,1),(17,1),(19,1)]
              (.node 735134400 1344 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 2095133040 1600 [(2,4),(3,4),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)]
              (.node 1396755360 1536 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty))
          (.node 3491888400 1920 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
            (.node 2793510720 1792 [(2,6),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)]
              (.node 2327925600 1728 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 4655851200 2016 [(2,6),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
              .empty
              .empty)))))
    (.node 1686582097200 7200 [(2,4),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
      (.node 128501493120 4096 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
        (.node 41902660800 3360 [(2,6),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
          (.node 13967553600 2688 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
            (.node 10475665200 2400 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
              (.node 6983776800 2304 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 27935107200 3072 [(2,7),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
              (.node 20951330400 2880 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty))
          (.node 73329656400 3600 [(2,4),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]
            (.node 64250746560 3584 [(2,6),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 48886437600 3456 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 97772875200 4032 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]
              (.node 80313433200 3840 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
                .empty
                .empty)
              .empty)))
        (.node 481880599200 5760 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
          (.node 240940299600 4800 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
            (.node 160626866400 4608 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 146659312800 4320 [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty)
            (.node 321253732800 5376 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 293318625600 5040 [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]
                .empty
                .empty)
              .empty))
          (.node 1124388064800 6912 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
            (.node 963761198400 6720 [(2,6),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 642507465600 6144 [(2,7),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
                .empty
                .empty)
              .empty)
            (.node 1606268664000 7168 [(2,6),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
              .empty
              .empty))))
      (.node 32607253879200 13824 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
        (.node 6746328388800 10080 [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
          (.node 3212537328000 8192 [(2,7),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
            (.node 2248776129600 8064 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 1927522396800 7680 [(2,7),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]
                .empty
                .empty)
              .empty)
            (.node 4497552259200 9216 [(2,7),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 3373164194400 8640 [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
                .empty
                .empty)
              .empty))
          (.node 13492656777600 11520 [(2,7),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
            (.node 9316358251200 10752 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
              (.node 8995104518400 10368 [(2,8),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
                .empty
                .empty)
              .empty)
            (.node 26985313555200 12960 [(2,8),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)]
              (.node 18632716502400 12288 [(2,7),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
                .empty
                .empty)
              .empty)))
        (.node 130429015516800 18432 [(2,7),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
          (.node 65214507758400 16128 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
            (.node 48910880818800 14400 [(2,4),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
              (.node 46581791256000 14336 [(2,6),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
                .empty
                .empty)
              .empty)
            (.node 97821761637600 17280 [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
              (.node 93163582512000 16384 [(2,7),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
                .empty
                .empty)
              .empty))
          (.node 391287046550400 23040 [(2,7),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
            (.node 260858031033600 20736 [(2,8),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
              (.node 195643523275200 20160 [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
                .empty
                .empty)
              .empty)
            (.node 782574093100800 25920 [(2,8),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)]
              .empty
              .empty)))))))

def w29 : w18 :=
  (.node 131040 144 [(2,5),(3,2),(5,1),(7,1),(13,1)]
  (.node 1440 36 [(2,5),(3,2),(5,1)]
    (.node 108 12 [(2,2),(3,3)]
      (.node 20 6 [(2,2),(5,1)]
        (.node 6 4 [(2,1),(3,1)]
          (.node 3 2 [(3,1)]
            (.node 2 2 [(2,1)]
              (.node 1 1 []
                .empty
                .empty)
              .empty)
            (.node 4 3 [(2,2)]
              .empty
              .empty))
          (.node 12 6 [(2,2),(3,1)]
            (.node 10 4 [(2,1),(5,1)]
              (.node 8 4 [(2,3)]
                .empty
                .empty)
              .empty)
            (.node 18 6 [(2,1),(3,2)]
              .empty
              .empty)))
        (.node 60 12 [(2,2),(3,1),(5,1)]
          (.node 36 9 [(2,2),(3,2)]
            (.node 30 8 [(2,1),(3,1),(5,1)]
              (.node 24 8 [(2,3),(3,1)]
                .empty
                .empty)
              .empty)
            (.node 48 10 [(2,4),(3,1)]
              .empty
              .empty))
          (.node 90 12 [(2,1),(3,2),(5,1)]
            (.node 84 12 [(2,2),(3,1),(7,1)]
              (.node 72 12 [(2,3),(3,2)]
                .empty
                .empty)
              .empty)
            (.node 96 12 [(2,5),(3,1)]
              .empty
              .empty))))
      (.node 540 24 [(2,2),(3,3),(5,1)]
        (.node 336 20 [(2,4),(3,1),(7,1)]
          (.node 180 18 [(2,2),(3,2),(5,1)]
            (.node 168 16 [(2,3),(3,1),(7,1)]
              (.node 120 16 [(2,3),(3,1),(5,1)]
                .empty
                .empty)
              .empty)
            (.node 240 20 [(2,4),(3,1),(5,1)]
              .empty
              .empty))
          (.node 480 24 [(2,5),(3,1),(5,1)]
            (.node 420 24 [(2,2),(3,1),(5,1),(7,1)]
              (.node 360 24 [(2,3),(3,2),(5,1)]
                .empty
                .empty)
              .empty)
            (.node 504 24 [(2,3),(3,2),(7,1)]
              .empty
              .empty)))
        (.node 720 30 [(2,4),(3,2),(5,1)]
          (.node 660 24 [(2,2),(3,1),(5,1),(11,1)]
            (.node 630 24 [(2,1),(3,2),(5,1),(7,1)]
              (.node 600 24 [(2,3),(3,1),(5,2)]
                .empty
                .empty)
              .empty)
            (.node 672 24 [(2,5),(3,1),(7,1)]
              .empty
              .empty))
          (.node 1080 32 [(2,3),(3,3),(5,1)]
            (.node 840 32 [(2,3),(3,1),(5,1),(7,1)]
              .empty
              .empty)
            (.node 1260 36 [(2,2),(3,2),(5,1),(7,1)]
              .empty
              .empty)))))
    (.node 20160 84 [(2,6),(3,2),(5,1),(7,1)]
      (.node 4680 48 [(2,3),(3,2),(5,1),(13,1)]
        (.node 3780 48 [(2,2),(3,3),(5,1),(7,1)]
          (.node 2520 48 [(2,3),(3,2),(5,1),(7,1)]
            (.node 2160 40 [(2,4),(3,3),(5,1)]
              (.node 1680 40 [(2,4),(3,1),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 3360 48 [(2,5),(3,1),(5,1),(7,1)]
              .empty
              .empty))
          (.node 4320 48 [(2,5),(3,3),(5,1)]
            (.node 4200 48 [(2,3),(3,1),(5,2),(7,1)]
              (.node 3960 48 [(2,3),(3,2),(5,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 4620 48 [(2,2),(3,1),(5,1),(7,1),(11,1)]
              .empty
              .empty)))
        (.node 12600 72 [(2,3),(3,2),(5,2),(7,1)]
          (.node 9240 64 [(2,3),(3,1),(5,1),(7,1),(11,1)]
            (.node 7560 64 [(2,3),(3,3),(5,1),(7,1)]
              (.node 5040 60 [(2,4),(3,2),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 10080 72 [(2,5),(3,2),(5,1),(7,1)]
              .empty
              .empty))
          (.node 15120 80 [(2,4),(3,3),(5,1),(7,1)]
            (.node 13860 72 [(2,2),(3,2),(5,1),(7,1),(11,1)]
              .empty
              .empty)
            (.node 18480 80 [(2,4),(3,1),(5,1),(7,1),(11,1)]
              .empty
              .empty))))
      (.node 43680 96 [(2,5),(3,1),(5,1),(7,1),(13,1)]
        (.node 36960 96 [(2,5),(3,1),(5,1),(7,1),(11,1)]
          (.node 30240 96 [(2,5),(3,3),(5,1),(7,1)]
            (.node 27720 96 [(2,3),(3,2),(5,1),(7,1),(11,1)]
              (.node 25200 90 [(2,4),(3,2),(5,2),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 32760 96 [(2,3),(3,2),(5,1),(7,1),(13,1)]
              .empty
              .empty))
          (.node 41580 96 [(2,2),(3,3),(5,1),(7,1),(11,1)]
            (.node 40320 96 [(2,7),(3,2),(5,1),(7,1)]
              (.node 37800 96 [(2,3),(3,3),(5,2),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 42840 96 [(2,3),(3,2),(5,1),(7,1),(17,1)]
              .empty
              .empty)))
        (.node 75600 120 [(2,4),(3,3),(5,2),(7,1)]
          (.node 55440 120 [(2,4),(3,2),(5,1),(7,1),(11,1)]
            (.node 50400 108 [(2,5),(3,2),(5,2),(7,1)]
              (.node 45360 100 [(2,4),(3,4),(5,1),(7,1)]
                .empty
                .empty)
              .empty)
            (.node 65520 120 [(2,4),(3,2),(5,1),(7,1),(13,1)]
              .empty
              .empty))
          (.node 98280 128 [(2,3),(3,3),(5,1),(7,1),(13,1)]
            (.node 83160 128 [(2,3),(3,3),(5,1),(7,1),(11,1)]
              .empty
              .empty)
            (.node 110880 144 [(2,5),(3,2),(5,1),(7,1),(11,1)]
              .empty
              .empty))))))
  (.node 2827440 320 [(2,4),(3,3),(5,1),(7,1),(11,1),(17,1)]
    (.node 554400 216 [(2,5),(3,2),(5,2),(7,1),(11,1)]
      (.node 332640 192 [(2,5),(3,3),(5,1),(7,1),(11,1)]
        (.node 196560 160 [(2,4),(3,3),(5,1),(7,1),(13,1)]
          (.node 163800 144 [(2,3),(3,2),(5,2),(7,1),(13,1)]
            (.node 151200 144 [(2,5),(3,3),(5,2),(7,1)]
              (.node 138600 144 [(2,3),(3,2),(5,2),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 166320 160 [(2,4),(3,3),(5,1),(7,1),(11,1)]
              .empty
              .empty))
          (.node 277200 180 [(2,4),(3,2),(5,2),(7,1),(11,1)]
            (.node 262080 168 [(2,6),(3,2),(5,1),(7,1),(13,1)]
              (.node 221760 168 [(2,6),(3,2),(5,1),(7,1),(11,1)]
                .empty
                .empty)
              .empty)
            (.node 327600 180 [(2,4),(3,2),(5,2),(7,1),(13,1)]
              .empty
              .empty)))
        (.node 471240 192 [(2,3),(3,2),(5,1),(7,1),(11,1),(17,1)]
          (.node 415800 192 [(2,3),(3,3),(5,2),(7,1),(11,1)]
            (.node 393120 192 [(2,5),(3,3),(5,1),(7,1),(13,1)]
              (.node 360360 192 [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 443520 192 [(2,7),(3,2),(5,1),(7,1),(11,1)]
              .empty
              .empty))
          (.node 491400 192 [(2,3),(3,3),(5,2),(7,1),(13,1)]
            (.node 480480 192 [(2,5),(3,1),(5,1),(7,1),(11,1),(13,1)]
              .empty
              .empty)
            (.node 498960 200 [(2,4),(3,4),(5,1),(7,1),(11,1)]
              .empty
              .empty))))
      (.node 1330560 256 [(2,7),(3,3),(5,1),(7,1),(11,1)]
        (.node 942480 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(17,1)]
          (.node 720720 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(13,1)]
            (.node 665280 224 [(2,6),(3,3),(5,1),(7,1),(11,1)]
              (.node 655200 216 [(2,5),(3,2),(5,2),(7,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 831600 240 [(2,4),(3,3),(5,2),(7,1),(11,1)]
              .empty
              .empty))
          (.node 1053360 240 [(2,4),(3,2),(5,1),(7,1),(11,1),(19,1)]
            (.node 997920 240 [(2,5),(3,4),(5,1),(7,1),(11,1)]
              (.node 982800 240 [(2,4),(3,3),(5,2),(7,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 1081080 256 [(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]
              .empty
              .empty)))
        (.node 1884960 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(17,1)]
          (.node 1663200 288 [(2,5),(3,3),(5,2),(7,1),(11,1)]
            (.node 1441440 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1)]
              (.node 1413720 256 [(2,3),(3,3),(5,1),(7,1),(11,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 1801800 288 [(2,3),(3,2),(5,2),(7,1),(11,1),(13,1)]
              .empty
              .empty))
          (.node 2106720 288 [(2,5),(3,2),(5,1),(7,1),(11,1),(19,1)]
            (.node 1965600 288 [(2,5),(3,3),(5,2),(7,1),(13,1)]
              .empty
              .empty)
            (.node 2162160 320 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1)]
              .empty
              .empty)))))
    (.node 17297280 512 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1)]
      (.node 6486480 400 [(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]
        (.node 5405400 384 [(2,3),(3,3),(5,2),(7,1),(11,1),(13,1)]
          (.node 3603600 360 [(2,4),(3,2),(5,2),(7,1),(11,1),(13,1)]
            (.node 3326400 336 [(2,6),(3,3),(5,2),(7,1),(11,1)]
              (.node 2882880 336 [(2,6),(3,2),(5,1),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 4324320 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1)]
              .empty
              .empty))
          (.node 6126120 384 [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)]
            (.node 5765760 384 [(2,7),(3,2),(5,1),(7,1),(11,1),(13,1)]
              (.node 5654880 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 6320160 384 [(2,5),(3,3),(5,1),(7,1),(11,1),(19,1)]
              .empty
              .empty)))
        (.node 12972960 480 [(2,5),(3,4),(5,1),(7,1),(11,1),(13,1)]
          (.node 10810800 480 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)]
            (.node 8648640 448 [(2,6),(3,3),(5,1),(7,1),(11,1),(13,1)]
              (.node 7207200 432 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 12252240 480 [(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)]
              .empty
              .empty))
          (.node 14137200 480 [(2,4),(3,3),(5,2),(7,1),(11,1),(17,1)]
            (.node 13693680 480 [(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(19,1)]
              .empty
              .empty)
            (.node 14414400 504 [(2,6),(3,2),(5,2),(7,1),(11,1),(13,1)]
              .empty
              .empty))))
      (.node 31600800 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(19,1)]
        (.node 27387360 576 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1),(19,1)]
          (.node 21621600 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]
            (.node 20540520 512 [(2,3),(3,3),(5,1),(7,1),(11,1),(13,1),(19,1)]
              (.node 18378360 512 [(2,3),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 24504480 576 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)]
              .empty
              .empty))
          (.node 30270240 576 [(2,5),(3,3),(5,1),(7,2),(11,1),(13,1)]
            (.node 28828800 576 [(2,7),(3,2),(5,2),(7,1),(11,1),(13,1)]
              (.node 28274400 576 [(2,5),(3,3),(5,2),(7,1),(11,1),(17,1)]
                .empty
                .empty)
              .empty)
            (.node 30630600 576 [(2,3),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1)]
              .empty
              .empty)))
        (.node 49008960 672 [(2,6),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)]
          (.node 41081040 640 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(19,1)]
            (.node 36756720 640 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]
              (.node 32432400 600 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]
                .empty
                .empty)
              .empty)
            (.node 43243200 672 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1)]
              .empty
              .empty))
          (.node 56548800 672 [(2,6),(3,3),(5,2),(7,1),(11,1),(17,1)]
            (.node 54774720 672 [(2,6),(3,2),(5,1),(7,1),(11,1),(13,1),(19,1)]
              .empty
              .empty)
            (.node 60540480 672 [(2,6),(3,3),(5,1),(7,2),(11,1),(13,1)]
              .empty
              .empty)))))))

def w30 : List ℕ := [1,2,3,4,6,8,10,12,18,20,24,30,36,48,60,72,84,90,96,108,120,168,180,240,336,360,420,480,504,540,600,630,660,672,720,840,1080,1260,1440,1680,2160,2520,3360,3780,3960,4200,4320,4620,4680,5040,7560,9240,10080,12600,13860,15120,18480,20160,25200,27720,30240,32760,36960,37800,40320,41580,42840,43680,45360,50400,55440,65520,75600,83160,98280,110880,131040,138600,151200,163800,166320,196560,221760,262080,277200,327600,332640,360360,393120,415800,443520,471240,480480,491400,498960,554400,655200,665280,720720,831600,942480,982800,997920,1053360,1081080,1330560,1413720,1441440,1663200,1801800,1884960,1965600,2106720,2162160,2827440,2882880,3326400,3603600,4324320,5405400,5654880,5765760,6126120,6320160,6486480,7207200,8648640,10810800,12252240,12972960,13693680,14137200,14414400,17297280,18378360,20540520,21621600,24504480,27387360,28274400,28828800,30270240,30630600,31600800,32432400,36756720,41081040,43243200,49008960,54774720,56548800,60540480]

def w31 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  ([(2,5),(3,5),(5,1),(7,1),(11,1),(17,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(383,1),(147647,1)],[(2,2),(3,1)]),
  ([(2,1),(37,1),(47,1),(71,1),(229,1)],[(2,2),(3,2),(5,1),(7,1)]),
  ([(3,1),(18849601,1)],[(2,2),(3,1)]),
  ([(2,2),(13,1),(67,1),(16231,1)],[(2,4),(3,2),(5,1)]),
  ([(2,1),(3,1),(1409,1),(6689,1)],[(2,2),(3,2),(5,1)]),
  ([(2,3),(7068601,1)],[(2,2),(3,2)]),
  ([(2,1),(5,1),(5654881,1)],[(2,2),(3,2)]),
  ([(2,2),(3,1),(23,1),(204887,1)],[(2,4),(3,2),(5,1)]),
  ([(2,1),(3,2),(3141601,1)],[(2,3),(3,1),(5,1)]),
  ([(2,2),(5,1),(89,1),(31769,1)],[(2,4),(3,2),(5,1)]),
  ([(2,3),(3,1),(479,1),(4919,1)],[(2,2),(3,2),(5,1),(7,1)]),
  ([(2,1),(3,1),(5,1),(13,1),(61,1),(2377,1)],[(2,5),(3,2),(5,1),(7,1)]),
  ([(2,2),(3,2),(31,1),(50671,1)],[(2,4),(3,1),(5,1),(7,1)]),
  ([(2,4),(3,1),(1178101,1)],[(2,3),(3,2),(5,1)]),
  ([(2,2),(3,1),(5,1),(547,1),(1723,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,3),(3,2),(167,1),(4703,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,2),(3,1),(7,1),(673201,1)],[(2,4),(3,2),(5,1)]),
  ([(2,1),(3,2),(5,1),(101,1),(6221,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,5),(3,1),(47,1),(83,1),(151,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,2),(3,3),(13,1),(40277,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,3),(3,1),(5,1),(471241,1)],[(2,2),(3,2),(5,1),(7,1)]),
  ([(2,3),(3,1),(7,1),(463,1),(727,1)],[(2,5),(3,2),(5,1),(7,1)]),
  ([(2,2),(3,2),(5,1),(314161,1)],[(2,4),(3,1),(5,1),(7,1)]),
  ([(2,4),(3,1),(5,1),(235621,1)],[(2,3),(3,2),(5,1),(7,1)]),
  ([(2,4),(3,1),(7,2),(24043,1)],[(2,3),(3,3),(5,1),(7,1)]),
  ([(2,3),(3,2),(5,1),(157081,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,2),(3,1),(5,1),(7,1),(13,1),(10357,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,5),(3,1),(5,1),(117811,1)],[(2,4),(3,2),(5,1),(7,1)]),
  ([(2,3),(3,2),(7,1),(29,1),(53,1),(73,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,2),(3,4),(5,1),(67,1),(521,1)],[(2,3),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,1),(5,2),(307,2)],[(2,4),(3,3),(5,1),(7,1)]),
  ([(2,1),(3,2),(5,1),(7,2),(12823,1)],[(2,4),(3,3),(5,1),(7,1)]),
  ([(2,2),(3,1),(5,1),(11,1),(47,1),(1823,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,5),(3,1),(7,1),(19,1),(43,1),(103,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,4),(3,2),(5,1),(78541,1)],[(2,3),(3,3),(5,1),(7,1)]),
  ([(2,3),(3,1),(5,1),(7,1),(23,1),(2927,1)],[(2,5),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,3),(5,1),(52361,1)],[(2,5),(3,2),(5,1),(7,1)]),
  ([(2,2),(3,2),(5,1),(7,1),(37,1),(1213,1)],[(2,4),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,5),(3,2),(5,1),(173,1),(227,1)],[(2,4),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,4),(3,1),(5,1),(7,1),(41,1),(821,1)],[(2,6),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,4),(3,5),(5,1),(2909,1)],[(2,3),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,2),(5,1),(7,1),(22441,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,5),(3,1),(5,1),(7,1),(16831,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,2),(3,4),(5,1),(7,1),(4987,1)],[(2,3),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,2),(5,1),(11,1),(14281,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,3),(3,1),(5,3),(7,1),(2693,1)],[(2,5),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,5),(3,3),(5,1),(13,1),(19,1),(53,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,2),(3,1),(5,1),(7,1),(11,1),(12241,1)],[(2,4),(3,4),(5,1),(7,1)]),
  ([(2,4),(3,2),(5,1),(7,3),(229,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,3),(5,1),(7,1),(7481,1)],[(2,5),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,1),(5,1),(7,1),(11,1),(6121,1)],[(2,5),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,5),(3,2),(5,1),(7,1),(31,1),(181,1)],[(2,4),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,2),(5,2),(7,1),(67,2)],[(2,6),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,2),(3,2),(5,1),(7,2),(11,2),(53,1)],[(2,6),(3,2),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,4),(5,1),(7,1),(29,1),(43,1)],[(2,5),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,1),(5,1),(7,1),(11,1),(3061,1)],[(2,6),(3,2),(5,1),(7,1),(11,1)]),
  ([(2,7),(3,2),(5,1),(7,1),(23,1),(61,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,2),(5,3),(7,1),(449,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,2),(5,1),(7,1),(11,1),(13,1),(157,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,3),(5,1),(7,1),(1871,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,5),(3,1),(5,1),(7,1),(11,1),(1531,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,4),(5,2),(7,1),(499,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,6),(3,2),(5,1),(7,2),(401,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,2),(3,3),(5,1),(7,1),(11,1),(1361,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,3),(3,2),(5,1),(7,1),(17,1),(1321,1)],[(2,4),(3,4),(5,1),(7,1),(11,1)]),
  ([(2,4),(3,3),(5,1),(7,1),(19,1),(197,1)],[(2,6),(3,2),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,2),(5,2),(7,1),(1123,1)],[(2,6),(3,3),(5,1),(7,1),(11,1)]),
  ([(2,4),(3,2),(5,1),(7,1),(11,1),(1021,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,3),(5,2),(7,2),(107,1)],[(2,5),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,4),(5,1),(7,1),(11,1),(227,1)],[(2,6),(3,2),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,2),(5,1),(7,2),(11,1),(73,1)],[(2,6),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,2),(5,2),(7,1),(11,1),(409,1)],[(2,4),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,4),(5,5),(7,1)],[(2,5),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,3),(5,1),(7,1),(11,2),(31,1)],[(2,6),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,14),(3,2),(5,1),(7,1),(11,1)],[(2,5),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,2),(5,3),(7,1),(11,1),(41,1)],[(2,6),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,5),(5,1),(7,1),(11,1),(19,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,3),(5,2),(7,1),(11,1),(137,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,6),(3,2),(5,1),(7,1),(11,1),(257,1)],[(2,4),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,2),(5,1),(7,1),(11,3),(17,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,3),(5,1),(7,4),(11,1)],[(2,5),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,2),(5,2),(7,1),(11,1),(103,1)],[(2,6),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,7),(3,3),(5,1),(7,1),(11,1),(43,1)],[(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,4),(5,2),(7,1),(11,1),(23,1)],[(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,4),(3,2),(5,1),(7,1),(11,1),(17,1),(61,1)],[(2,6),(3,2),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,3),(5,1),(7,1),(11,1),(173,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,2),(5,1),(7,1),(11,1),(1039,1)],[(2,3),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,6),(3,4),(5,1),(7,1),(11,1),(29,1)],[(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,3),(3,3),(5,1),(7,1),(11,1),(17,1),(41,1)],[(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,3),(5,3),(7,2),(11,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,2),(5,1),(7,1),(11,1),(17,1),(31,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,2),(5,1),(7,1),(11,1),(23,2)],[(2,6),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,4),(5,1),(7,2),(11,1),(17,1)],[(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,7),(3,5),(5,2),(7,1),(11,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,3),(5,1),(7,1),(11,2),(17,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,6),(5,1),(7,2),(11,1)],[(2,7),(3,3),(5,1),(7,1),(11,1),(13,1)]),
  ([(2,4),(3,3),(5,3),(7,1),(11,1),(17,1)],[(2,6),(3,3),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,5),(3,4),(5,2),(7,1),(11,1),(17,1)],[(2,5),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,5),(3,3),(5,2),(7,1),(11,1),(53,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1)]),
  ([(2,7),(3,3),(5,2),(7,1),(11,1),(17,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,5),(3,3),(5,1),(7,1),(11,1),(17,1),(29,1)],[(2,4),(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,5),(3,3),(5,2),(7,1),(11,1),(17,2)],[(2,6),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,5),(3,4),(5,2),(7,2),(11,1),(17,1)],[(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,7),(3,5),(5,2),(7,1),(11,1),(17,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1)]),
  ([(2,8),(3,3),(5,3),(7,1),(11,1),(17,1)],[(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1)])]

theorem w32 : w28.valid = true := by decide +kernel
theorem w33 : w29.valid = true := by decide +kernel

def w34 (f : List (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  w15 f.1 && w15 f.2 &&
    decide ((w12 f.2).1 < (w12 f.1).1 ∧ (w12 f.1).2 < (w12 f.2).2)

set_option maxRecDepth 8192 in
theorem w35 : w31.all w34 = true := by decide +kernel

def w36 : List ℕ := w31.map fun a => (w12 a.1).1

theorem w37 {n : ℕ} (h : n ∈ w36) : ¬w1 n := by
  obtain ⟨f,hf,he⟩ := List.mem_map.mp h
  obtain ⟨v,w⟩ := f
  have ok := List.all_eq_true.mp w35 _ hf
  simp only [w34, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hv := (w16 ok.1.1).2
  have hw := w16 ok.1.2
  change (w12 v).1=n at he
  intro hrec
  have smaller := hrec.2 _ hw.1 (he ▸ ok.2.1)
  rw [←he,hv,hw.2] at smaller
  exact (Nat.not_lt_of_ge smaller) ok.2.2




theorem w38 {n : ℕ} (hn : w1 n) (h13 : ¬13 ∣ n) : w7 w26 n (tau n) := by
  apply w8 _ n hn.1
  · intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp (by decide : w26.all (fun a => decide a.1.Prime) = true) s hs)
  · intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hq13 : q ≠ 13 := by rintro rfl; exact h13 hd
    have hbound : q ≤ 26 := w5 hn (p:=13) (by decide) (by decide) h13 hprime hd
    interval_cases q <;> first | decide | contradiction | norm_num at hprime
  · intro s hs
    simp only [w26,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.le_of_lt_succ (w6 (q:=2) (t:=4) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=3) (t:=3) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=5) (t:=2) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=7) (t:=2) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=11) (t:=2) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=17) (t:=1) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=19) (t:=1) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))
    · exact Nat.le_of_lt_succ (w6 (q:=23) (t:=1) hn (by decide : Nat.Prime 13) h13 (by decide) (by decide))

set_option maxRecDepth 8192 in
private theorem w39 :
    w9 0 w28.table.test w26.tail 1 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w40 :
    w9 0 w28.table.test w26.tail 2 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w41 :
    w9 0 w28.table.test w26.tail 4 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w42 :
    w9 0 w28.table.test w26.tail 8 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w43 :
    w9 0 w28.table.test w26.tail 16 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w44 :
    w9 0 w28.table.test w26.tail 32 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w45 :
    w9 0 w28.table.test w26.tail 64 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w46 :
    w9 0 w28.table.test w26.tail 128 8 = true := by decide +kernel

private theorem w47 : w9 0 w28.table.test w26 1 1 = true := by
  apply List.all_eq_true.mpr
  intro e he
  have h : e<8 := List.mem_range.mp he
  interval_cases e
  · exact w39
  · exact w40
  · exact w41
  · exact w42
  · exact w43
  · exact w44
  · exact w45
  · exact w46

set_option maxRecDepth 8192 in
private theorem w48 : w28.table.rows.all (fun a =>
    decide (13 ∣ a.1) || (w36.contains (a.1+56548800) &&
      (decide (a.1≤56548800) || w36.contains (a.1-56548800)))) = true := by decide +kernel

theorem w49 {n : ℕ} (hn : w1 n) (h13 : ¬13 ∣ n) :
    (¬w1 (n+56548800)) ∧ (56548800<n → ¬w1 (n-56548800)) := by
  have chk := w11 (w38 hn h13) hn.1 (Or.inl rfl) w47
  have mem := w17.record_mem hn (w18.correct w32) chk
  have he := List.all_eq_true.mp w48 (n,tau n) mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he
  rcases he with hp|⟨hu,hd⟩
  · exact (h13 hp).elim
  · refine ⟨w37 hu, ?_⟩
    intro hlt
    rcases hd with hl|hd
    · omega
    · exact w37 hd

theorem w50 {x : ℕ} (hx : w1 x) (hy : w1 (x+56548800)) : False := by
  by_cases hx13 : 13 ∣ x
  · have hy13 : ¬13 ∣ x+56548800 := by
      intro hc
      have h := (Nat.dvd_add_right hx13).mp hc
      norm_num at h
    have hlt : 56548800<x+56548800 := by have := hx.1; omega
    apply (w49 hy hy13).2 hlt
    simpa using hx
  · exact (w49 hx hx13).1 hy




set_option maxHeartbeats 5000000 in
private theorem w51 {n : ℕ} (hn : 0<n) (hb : n≤60540480) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ ¬p∣n ∧ p≤23 := by
  by_cases h3 : 3∣n
  swap
  · exact ⟨3,by decide,by decide,h3,by decide⟩
  by_cases h5 : 5∣n
  swap
  · exact ⟨5,by decide,by decide,h5,by decide⟩
  by_cases h7 : 7∣n
  swap
  · exact ⟨7,by decide,by decide,h7,by decide⟩
  by_cases h11 : 11∣n
  swap
  · exact ⟨11,by decide,by decide,h11,by decide⟩
  by_cases h13 : 13∣n
  swap
  · exact ⟨13,by decide,by decide,h13,by decide⟩
  by_cases h17 : 17∣n
  swap
  · exact ⟨17,by decide,by decide,h17,by decide⟩
  by_cases h19 : 19∣n
  swap
  · exact ⟨19,by decide,by decide,h19,by decide⟩
  by_cases h23 : 23∣n
  swap
  · exact ⟨23,by decide,by decide,h23,by decide⟩
  have prod15 : 15 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 3 5) h3 h5
  have prod105 : 105 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 15 7) prod15 h7
  have prod1155 : 1155 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 105 11) prod105 h11
  have prod15015 : 15015 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 1155 13) prod1155 h13
  have prod255255 : 255255 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 15015 17) prod15015 h17
  have prod4849845 : 4849845 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 255255 19) prod255255 h19
  have prod111546435 : 111546435 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4849845 23) prod4849845 h23
  exact False.elim ((Nat.not_le_of_gt (by decide : 60540480 < 111546435)) ((Nat.le_of_dvd hn prod111546435).trans hb))

theorem w52 {n : ℕ} (hn : w1 n) (hb : n≤60540480) : w7 w27 n (tau n) := by
  obtain ⟨p,hp,hp2,miss,hple⟩ := w51 hn.1 hb
  have primes : ∀ s ∈ w27, s.1.Prime := by
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp (by decide : w27.all (fun s => decide s.1.Prime)=true) s hs)
  apply w8 _ n hn.1 primes
  · intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hsmall := w5 hn hp hp2 miss hqprime (Nat.dvd_of_mem_primeFactors hq)
    have bound : q≤46 := by omega
    interval_cases q <;> first | decide | norm_num at hqprime
  · intro s hs
    have hr := of_decide_eq_true (List.all_eq_true.mp
      (by decide : w27.all (fun a => decide (60540480<a.1^(a.2+1)))=true) s hs)
    by_contra! h
    have ord : s.1^(n.factorization s.1) ≤ n := Nat.ordProj_le s.1 (by have := hn.1; omega)
    have le : s.1^(s.2+1) ≤ s.1^(n.factorization s.1) :=
      Nat.pow_le_pow_right (primes s hs).pos (by omega)
    exact Nat.not_lt_of_ge (le.trans (ord.trans hb)) hr

private def w53 : w17 :=
  (.node (8192,14) (.node (64,7) (.node (8,4) (.node (2,2) (.node (1,1) .empty .empty) (.node (4,3) .empty .empty)) (.node (32,6) (.node (16,5) .empty .empty) .empty)) (.node (1024,11) (.node (256,9) (.node (128,8) .empty .empty) (.node (512,10) .empty .empty)) (.node (4096,13) (.node (2048,12) .empty .empty) .empty))) (.node (1048576,21) (.node (131072,18) (.node (32768,16) (.node (16384,15) .empty .empty) (.node (65536,17) .empty .empty)) (.node (524288,20) (.node (262144,19) .empty .empty) .empty)) (.node (8388608,24) (.node (4194304,23) (.node (2097152,22) .empty .empty) .empty) (.node (33554432,26) (.node (16777216,25) .empty .empty) .empty))))

set_option maxRecDepth 8192 in
private theorem w54 : w23 60540480 2 25 w21 w53 = true := by decide +kernel

private theorem w55 : w20 60540480 [(2,25)] w53 :=
  w24 (by decide) (w22 60540480) w54

private def w56 : w17 :=
  (.node (20736,45) (.node (216,16) (.node (18,6) (.node (4,3) (.node (2,2) (.node (1,1) .empty .empty) (.node (3,2) .empty .empty)) (.node (8,4) (.node (6,4) .empty .empty) (.node (12,6) .empty .empty))) (.node (72,12) (.node (36,9) (.node (24,8) .empty .empty) (.node (48,10) .empty .empty)) (.node (108,12) (.node (96,12) .empty .empty) (.node (144,15) .empty .empty)))) (.node (2592,30) (.node (864,24) (.node (432,20) (.node (288,18) .empty .empty) (.node (576,21) .empty .empty)) (.node (1296,25) (.node (1152,24) .empty .empty) (.node (1728,28) .empty .empty))) (.node (7776,36) (.node (5184,35) (.node (3456,32) .empty .empty) (.node (6912,36) .empty .empty)) (.node (13824,40) (.node (10368,40) .empty .empty) (.node (15552,42) .empty .empty))))) (.node (1492992,84) (.node (186624,63) (.node (82944,55) (.node (41472,50) (.node (31104,48) .empty .empty) (.node (62208,54) .empty .empty)) (.node (124416,60) (.node (93312,56) .empty .empty) (.node (165888,60) .empty .empty))) (.node (559872,72) (.node (373248,70) (.node (248832,66) .empty .empty) (.node (497664,72) .empty .empty)) (.node (995328,78) (.node (746496,77) .empty .empty) (.node (1119744,80) .empty .empty)))) (.node (11943936,105) (.node (4478976,96) (.node (2239488,88) (.node (1990656,84) .empty .empty) (.node (2985984,91) .empty .empty)) (.node (6718464,99) (.node (5971968,98) .empty .empty) (.node (8957952,104) .empty .empty))) (.node (26873856,117) (.node (17915904,112) (.node (13436928,108) .empty .empty) (.node (23887872,112) .empty .empty)) (.node (40310784,120) (.node (35831808,120) .empty .empty) (.node (53747712,126) .empty .empty))))))

set_option maxRecDepth 8192 in
private theorem w57 : w23 60540480 3 16 w53 w56 = true := by decide +kernel

private theorem w58 : w20 60540480 [(3,16),(2,25)] w56 :=
  w24 (by decide) w55 w57

private def w59 : w17 :=
  (.node (21600,72) (.node (240,20) (.node (24,8) (.node (8,4) (.node (3,2) (.node (2,2) (.node (1,1) .empty .empty) .empty) (.node (6,4) (.node (4,3) .empty .empty) .empty)) (.node (18,6) (.node (12,6) (.node (10,4) .empty .empty) .empty) (.node (20,6) .empty .empty))) (.node (90,12) (.node (48,10) (.node (36,9) (.node (30,8) .empty .empty) .empty) (.node (72,12) (.node (60,12) .empty .empty) .empty)) (.node (120,16) (.node (108,12) (.node (96,12) .empty .empty) .empty) (.node (180,18) .empty .empty)))) (.node (3600,45) (.node (1080,32) (.node (540,24) (.node (480,24) (.node (360,24) .empty .empty) .empty) (.node (720,30) (.node (600,24) .empty .empty) .empty)) (.node (2160,40) (.node (1800,36) (.node (1440,36) .empty .empty) .empty) (.node (2880,42) .empty .empty))) (.node (8640,56) (.node (5760,48) (.node (5400,48) (.node (4320,48) .empty .empty) .empty) (.node (7200,54) (.node (6480,50) .empty .empty) .empty)) (.node (14400,63) (.node (12960,60) (.node (10800,60) .empty .empty) .empty) (.node (17280,64) .empty .empty))))) (.node (1296000,160) (.node (259200,120) (.node (108000,96) (.node (43200,84) (.node (32400,75) (.node (28800,72) .empty .empty) .empty) (.node (86400,96) (.node (64800,90) .empty .empty) .empty)) (.node (194400,108) (.node (172800,108) (.node (129600,105) .empty .empty) .empty) (.node (216000,112) .empty .empty))) (.node (648000,140) (.node (388800,126) (.node (345600,120) (.node (324000,120) .empty .empty) .empty) (.node (518400,135) (.node (432000,128) .empty .empty) .empty)) (.node (972000,144) (.node (864000,144) (.node (777600,144) .empty .empty) .empty) (.node (1036800,150) .empty .empty)))) (.node (11664000,224) (.node (3888000,192) (.node (2332800,168) (.node (1944000,168) (.node (1555200,162) .empty .empty) .empty) (.node (3110400,180) (.node (2592000,180) .empty .empty) .empty)) (.node (7776000,216) (.node (6480000,200) (.node (5184000,200) .empty .empty) .empty) (.node (10368000,220) .empty .empty))) (.node (23328000,252) (.node (19440000,240) (.node (15552000,240) (.node (12960000,225) .empty .empty) .empty) (.node (20736000,240) .empty .empty)) (.node (46656000,280) (.node (38880000,270) (.node (31104000,264) .empty .empty) .empty) (.node (58320000,280) .empty .empty))))))

set_option maxRecDepth 8192 in
private theorem w60 : w23 60540480 5 11 w56 w59 = true := by decide +kernel

private theorem w61 : w20 60540480 [(5,11),(3,16),(2,25)] w59 :=
  w24 (by decide) w58 w60

private def w62 : w17 :=
  (.node (37800,96) (.node (420,24) (.node (48,10) (.node (10,4) (.node (4,3) (.node (2,2) (.node (1,1) .empty .empty) (.node (3,2) .empty .empty)) (.node (8,4) (.node (6,4) .empty .empty) .empty)) (.node (24,8) (.node (18,6) (.node (12,6) .empty .empty) (.node (20,6) .empty .empty)) (.node (36,9) (.node (30,8) .empty .empty) .empty))) (.node (120,16) (.node (90,12) (.node (72,12) (.node (60,12) .empty .empty) (.node (84,12) .empty .empty)) (.node (108,12) (.node (96,12) .empty .empty) .empty)) (.node (240,20) (.node (180,18) (.node (168,16) .empty .empty) .empty) (.node (360,24) (.node (336,20) .empty .empty) .empty)))) (.node (2520,48) (.node (720,30) (.node (600,24) (.node (504,24) (.node (480,24) .empty .empty) (.node (540,24) .empty .empty)) (.node (672,24) (.node (630,24) .empty .empty) .empty)) (.node (1440,36) (.node (1080,32) (.node (840,32) .empty .empty) (.node (1260,36) .empty .empty)) (.node (2160,40) (.node (1680,40) .empty .empty) .empty))) (.node (10080,72) (.node (4320,48) (.node (3780,48) (.node (3360,48) .empty .empty) (.node (4200,48) .empty .empty)) (.node (7560,64) (.node (5040,60) .empty .empty) .empty)) (.node (20160,84) (.node (15120,80) (.node (12600,72) .empty .empty) .empty) (.node (30240,96) (.node (25200,90) .empty .empty) .empty))))) (.node (1814400,240) (.node (423360,168) (.node (100800,126) (.node (60480,112) (.node (45360,100) (.node (40320,96) .empty .empty) (.node (50400,108) .empty .empty)) (.node (90720,120) (.node (75600,120) .empty .empty) .empty)) (.node (211680,144) (.node (151200,144) (.node (120960,128) .empty .empty) (.node (201600,144) .empty .empty)) (.node (302400,168) (.node (226800,150) .empty .empty) .empty))) (.node (1058400,216) (.node (756000,192) (.node (529200,180) (.node (453600,180) .empty .empty) (.node (604800,192) .empty .empty)) (.node (907200,210) (.node (846720,192) .empty .empty) .empty)) (.node (1411200,216) (.node (1360800,216) (.node (1209600,216) .empty .empty) .empty) (.node (1587600,225) (.node (1512000,224) .empty .empty) .empty)))) (.node (10584000,336) (.node (5292000,288) (.node (3175200,270) (.node (2721600,252) (.node (2116800,252) .empty .empty) (.node (3024000,256) .empty .empty)) (.node (4233600,288) (.node (3628800,270) .empty .empty) .empty)) (.node (6350400,315) (.node (6048000,288) (.node (5443200,288) .empty .empty) .empty) (.node (9525600,324) (.node (8467200,324) .empty .empty) .empty))) (.node (25401600,405) (.node (18144000,360) (.node (15876000,360) (.node (12700800,360) .empty .empty) (.node (16934400,360) .empty .empty)) (.node (21168000,384) (.node (19051200,378) .empty .empty) .empty)) (.node (42336000,432) (.node (38102400,432) (.node (31752000,420) .empty .empty) .empty) (.node (50803200,450) (.node (47628000,432) .empty .empty) .empty))))))

set_option maxRecDepth 8192 in
private theorem w63 : w23 60540480 7 9 w59 w62 = true := by decide +kernel

private theorem w64 : w20 60540480 [(7,9),(5,11),(3,16),(2,25)] w62 :=
  w24 (by decide) w61 w63

private def w65 : w17 :=
  (.node (20160,84) (.node (504,24) (.node (60,12) (.node (12,6) (.node (4,3) (.node (2,2) (.node (1,1) .empty .empty) (.node (3,2) .empty .empty)) (.node (8,4) (.node (6,4) .empty .empty) (.node (10,4) .empty .empty))) (.node (30,8) (.node (20,6) (.node (18,6) .empty .empty) (.node (24,8) .empty .empty)) (.node (48,10) (.node (36,9) .empty .empty) .empty))) (.node (168,16) (.node (96,12) (.node (84,12) (.node (72,12) .empty .empty) (.node (90,12) .empty .empty)) (.node (120,16) (.node (108,12) .empty .empty) .empty)) (.node (360,24) (.node (240,20) (.node (180,18) .empty .empty) (.node (336,20) .empty .empty)) (.node (480,24) (.node (420,24) .empty .empty) .empty)))) (.node (3360,48) (.node (840,32) (.node (660,24) (.node (600,24) (.node (540,24) .empty .empty) (.node (630,24) .empty .empty)) (.node (720,30) (.node (672,24) .empty .empty) .empty)) (.node (1680,40) (.node (1260,36) (.node (1080,32) .empty .empty) (.node (1440,36) .empty .empty)) (.node (2520,48) (.node (2160,40) .empty .empty) .empty))) (.node (7560,64) (.node (4320,48) (.node (3960,48) (.node (3780,48) .empty .empty) (.node (4200,48) .empty .empty)) (.node (5040,60) (.node (4620,48) .empty .empty) .empty)) (.node (13860,72) (.node (10080,72) (.node (9240,64) .empty .empty) (.node (12600,72) .empty .empty)) (.node (18480,80) (.node (15120,80) .empty .empty) .empty))))) (.node (1330560,256) (.node (138600,144) (.node (41580,96) (.node (36960,96) (.node (27720,96) (.node (25200,90) .empty .empty) (.node (30240,96) .empty .empty)) (.node (40320,96) (.node (37800,96) .empty .empty) .empty)) (.node (75600,120) (.node (50400,108) (.node (45360,100) .empty .empty) (.node (55440,120) .empty .empty)) (.node (110880,144) (.node (83160,128) .empty .empty) .empty))) (.node (443520,192) (.node (277200,180) (.node (166320,160) (.node (151200,144) .empty .empty) (.node (221760,168) .empty .empty)) (.node (415800,192) (.node (332640,192) .empty .empty) .empty)) (.node (831600,240) (.node (554400,216) (.node (498960,200) .empty .empty) (.node (665280,224) .empty .empty)) (.node (1108800,252) (.node (997920,240) .empty .empty) .empty)))) (.node (13305600,432) (.node (4989600,360) (.node (2494800,300) (.node (2217600,288) (.node (1663200,288) .empty .empty) (.node (2328480,288) .empty .empty)) (.node (4656960,336) (.node (3326400,336) .empty .empty) .empty)) (.node (9313920,384) (.node (6652800,384) (.node (5821200,360) .empty .empty) (.node (8316000,384) .empty .empty)) (.node (11642400,432) (.node (9979200,420) .empty .empty) .empty))) (.node (29937600,504) (.node (17463600,450) (.node (15523200,432) (.node (14968800,432) .empty .empty) (.node (16632000,448) .empty .empty)) (.node (23284800,504) (.node (19958400,480) .empty .empty) .empty)) (.node (46569600,576) (.node (34927200,540) (.node (33264000,512) .empty .empty) (.node (39916800,540) .empty .empty)) (.node (59875200,576) (.node (58212000,576) .empty .empty) .empty))))))

set_option maxRecDepth 8192 in
private theorem w66 : w23 60540480 11 7 w62 w65 = true := by decide +kernel

private theorem w67 : w20 60540480 [(11,7),(7,9),(5,11),(3,16),(2,25)] w65 :=
  w24 (by decide) w64 w66

private def w68 : w17 :=
  (.node (37800,96) (.node (630,24) (.node (72,12) (.node (12,6) (.node (4,3) (.node (2,2) (.node (1,1) .empty .empty) (.node (3,2) .empty .empty)) (.node (8,4) (.node (6,4) .empty .empty) (.node (10,4) .empty .empty))) (.node (30,8) (.node (20,6) (.node (18,6) .empty .empty) (.node (24,8) .empty .empty)) (.node (48,10) (.node (36,9) .empty .empty) (.node (60,12) .empty .empty)))) (.node (240,20) (.node (108,12) (.node (90,12) (.node (84,12) .empty .empty) (.node (96,12) .empty .empty)) (.node (168,16) (.node (120,16) .empty .empty) (.node (180,18) .empty .empty))) (.node (480,24) (.node (360,24) (.node (336,20) .empty .empty) (.node (420,24) .empty .empty)) (.node (540,24) (.node (504,24) .empty .empty) (.node (600,24) .empty .empty))))) (.node (4620,48) (.node (1680,40) (.node (840,32) (.node (672,24) (.node (660,24) .empty .empty) (.node (720,30) .empty .empty)) (.node (1260,36) (.node (1080,32) .empty .empty) (.node (1440,36) .empty .empty))) (.node (3780,48) (.node (2520,48) (.node (2160,40) .empty .empty) (.node (3360,48) .empty .empty)) (.node (4200,48) (.node (3960,48) .empty .empty) (.node (4320,48) .empty .empty)))) (.node (15120,80) (.node (9240,64) (.node (5040,60) (.node (4680,48) .empty .empty) (.node (7560,64) .empty .empty)) (.node (12600,72) (.node (10080,72) .empty .empty) (.node (13860,72) .empty .empty))) (.node (27720,96) (.node (20160,84) (.node (18480,80) .empty .empty) (.node (25200,90) .empty .empty)) (.node (32760,96) (.node (30240,96) .empty .empty) (.node (36960,96) .empty .empty)))))) (.node (665280,224) (.node (166320,160) (.node (75600,120) (.node (45360,100) (.node (41580,96) (.node (40320,96) .empty .empty) (.node (43680,96) .empty .empty)) (.node (55440,120) (.node (50400,108) .empty .empty) (.node (65520,120) .empty .empty))) (.node (131040,144) (.node (98280,128) (.node (83160,128) .empty .empty) (.node (110880,144) .empty .empty)) (.node (151200,144) (.node (138600,144) .empty .empty) (.node (163800,144) .empty .empty)))) (.node (393120,192) (.node (277200,180) (.node (221760,168) (.node (196560,160) .empty .empty) (.node (262080,168) .empty .empty)) (.node (332640,192) (.node (327600,180) .empty .empty) (.node (360360,192) .empty .empty))) (.node (491400,192) (.node (443520,192) (.node (415800,192) .empty .empty) (.node (480480,192) .empty .empty)) (.node (554400,216) (.node (498960,200) .empty .empty) (.node (655200,216) .empty .empty))))) (.node (5405400,384) (.node (1663200,288) (.node (997920,240) (.node (831600,240) (.node (720720,240) .empty .empty) (.node (982800,240) .empty .empty)) (.node (1330560,256) (.node (1081080,256) .empty .empty) (.node (1441440,288) .empty .empty))) (.node (2882880,336) (.node (1965600,288) (.node (1801800,288) .empty .empty) (.node (2162160,320) .empty .empty)) (.node (3603600,360) (.node (3326400,336) .empty .empty) (.node (4324320,384) .empty .empty)))) (.node (17297280,512) (.node (8648640,448) (.node (6486480,400) (.node (5765760,384) .empty .empty) (.node (7207200,432) .empty .empty)) (.node (12972960,480) (.node (10810800,480) .empty .empty) (.node (14414400,504) .empty .empty))) (.node (32432400,600) (.node (28828800,576) (.node (21621600,576) .empty .empty) (.node (30270240,576) .empty .empty)) (.node (60540480,672) (.node (43243200,672) .empty .empty) .empty))))))

set_option maxRecDepth 8192 in
private theorem w69 : w23 60540480 13 6 w65 w68 = true := by decide +kernel

private theorem w70 : w20 60540480 [(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w68 :=
  w24 (by decide) w67 w69

private def w71 : w17 :=
  (.node (65520,120) (.node (840,32) (.node (90,12) (.node (18,6) (.node (6,4) (.node (3,2) (.node (2,2) (.node (1,1) .empty .empty) .empty) (.node (4,3) .empty .empty)) (.node (10,4) (.node (8,4) .empty .empty) (.node (12,6) .empty .empty))) (.node (48,10) (.node (30,8) (.node (24,8) (.node (20,6) .empty .empty) .empty) (.node (36,9) .empty .empty)) (.node (72,12) (.node (60,12) .empty .empty) (.node (84,12) .empty .empty)))) (.node (420,24) (.node (180,18) (.node (120,16) (.node (108,12) (.node (96,12) .empty .empty) .empty) (.node (168,16) .empty .empty)) (.node (336,20) (.node (240,20) .empty .empty) (.node (360,24) .empty .empty))) (.node (630,24) (.node (540,24) (.node (504,24) (.node (480,24) .empty .empty) .empty) (.node (600,24) .empty .empty)) (.node (672,24) (.node (660,24) .empty .empty) (.node (720,30) .empty .empty))))) (.node (12600,72) (.node (3960,48) (.node (2160,40) (.node (1440,36) (.node (1260,36) (.node (1080,32) .empty .empty) .empty) (.node (1680,40) .empty .empty)) (.node (3360,48) (.node (2520,48) .empty .empty) (.node (3780,48) .empty .empty))) (.node (5040,60) (.node (4620,48) (.node (4320,48) (.node (4200,48) .empty .empty) .empty) (.node (4680,48) .empty .empty)) (.node (9240,64) (.node (7560,64) .empty .empty) (.node (10080,72) .empty .empty)))) (.node (36960,96) (.node (25200,90) (.node (18480,80) (.node (15120,80) (.node (13860,72) .empty .empty) .empty) (.node (20160,84) .empty .empty)) (.node (30240,96) (.node (27720,96) .empty .empty) (.node (32760,96) .empty .empty))) (.node (43680,96) (.node (41580,96) (.node (40320,96) (.node (37800,96) .empty .empty) .empty) (.node (42840,96) .empty .empty)) (.node (50400,108) (.node (45360,100) .empty .empty) (.node (55440,120) .empty .empty)))))) (.node (1663200,288) (.node (415800,192) (.node (166320,160) (.node (131040,144) (.node (98280,128) (.node (83160,128) (.node (75600,120) .empty .empty) .empty) (.node (110880,144) .empty .empty)) (.node (151200,144) (.node (138600,144) .empty .empty) (.node (163800,144) .empty .empty))) (.node (327600,180) (.node (262080,168) (.node (221760,168) (.node (196560,160) .empty .empty) .empty) (.node (277200,180) .empty .empty)) (.node (360360,192) (.node (332640,192) .empty .empty) (.node (393120,192) .empty .empty)))) (.node (720720,240) (.node (498960,200) (.node (480480,192) (.node (471240,192) (.node (443520,192) .empty .empty) .empty) (.node (491400,192) .empty .empty)) (.node (655200,216) (.node (554400,216) .empty .empty) (.node (665280,224) .empty .empty))) (.node (1081080,256) (.node (982800,240) (.node (942480,240) (.node (831600,240) .empty .empty) .empty) (.node (997920,240) .empty .empty)) (.node (1413720,256) (.node (1330560,256) .empty .empty) (.node (1441440,288) .empty .empty))))) (.node (12252240,480) (.node (4324320,384) (.node (2827440,320) (.node (1965600,288) (.node (1884960,288) (.node (1801800,288) .empty .empty) .empty) (.node (2162160,320) .empty .empty)) (.node (3326400,336) (.node (2882880,336) .empty .empty) (.node (3603600,360) .empty .empty))) (.node (6486480,400) (.node (5765760,384) (.node (5654880,384) (.node (5405400,384) .empty .empty) .empty) (.node (6126120,384) .empty .empty)) (.node (8648640,448) (.node (7207200,432) .empty .empty) (.node (10810800,480) .empty .empty)))) (.node (28828800,576) (.node (18378360,512) (.node (14414400,504) (.node (14137200,480) (.node (12972960,480) .empty .empty) .empty) (.node (17297280,512) .empty .empty)) (.node (24504480,576) (.node (21621600,576) .empty .empty) (.node (28274400,576) .empty .empty))) (.node (43243200,672) (.node (32432400,600) (.node (30630600,576) (.node (30270240,576) .empty .empty) .empty) (.node (36756720,640) .empty .empty)) (.node (56548800,672) (.node (49008960,672) .empty .empty) (.node (60540480,672) .empty .empty)))))))

set_option maxRecDepth 8192 in
private theorem w72 : w23 60540480 17 6 w68 w71 = true := by decide +kernel

private theorem w73 : w20 60540480 [(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w71 :=
  w24 (by decide) w70 w72

set_option maxRecDepth 8192 in
private theorem w74 : w23 60540480 19 6 w71 w29.table = true := by decide +kernel

private theorem w75 : w20 60540480 [(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w73 w74

set_option maxRecDepth 8192 in
private theorem w76 : w23 60540480 23 5 w29.table w29.table = true := by decide +kernel

private theorem w77 : w20 60540480 [(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w75 w76

set_option maxRecDepth 8192 in
private theorem w78 : w23 60540480 29 5 w29.table w29.table = true := by decide +kernel

private theorem w79 : w20 60540480 [(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w77 w78

set_option maxRecDepth 8192 in
private theorem w80 : w23 60540480 31 5 w29.table w29.table = true := by decide +kernel

private theorem w81 : w20 60540480 [(31,5),(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w79 w80

set_option maxRecDepth 8192 in
private theorem w82 : w23 60540480 37 4 w29.table w29.table = true := by decide +kernel

private theorem w83 : w20 60540480 [(37,4),(31,5),(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w81 w82

set_option maxRecDepth 8192 in
private theorem w84 : w23 60540480 41 4 w29.table w29.table = true := by decide +kernel

private theorem w85 : w20 60540480 [(41,4),(37,4),(31,5),(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w83 w84

set_option maxRecDepth 8192 in
private theorem w86 : w23 60540480 43 4 w29.table w29.table = true := by decide +kernel

private theorem w87 : w20 60540480 [(43,4),(41,4),(37,4),(31,5),(29,5),(23,5),(19,6),(17,6),(13,6),(11,7),(7,9),(5,11),(3,16),(2,25)] w29.table :=
  w24 (by decide) w85 w86

theorem w88 {n : ℕ} (hn : w1 n) (hb : n≤60540480) :
    (n,tau n) ∈ w29.table.rows :=
  w25 hn (w52 hn hb) hb w87 (w18.correct w33)

set_option maxRecDepth 8192 in
private theorem w89 : (w29.table.rows.map Prod.fst).toFinset = w30.toFinset := by decide +kernel

set_option maxRecDepth 8192 in
private theorem w90 : w29.table.rows.all (fun a =>
    decide (a.1≤60540480) && w29.table.rows.all (fun b =>
      decide (a.1≤b.1 → a.2≤b.2))) = true := by decide +kernel

theorem w91 {n : ℕ} (hb : n≤60540480) : w1 n ↔ n∈w30 := by
  constructor
  · intro hn
    have h : n∈(w29.table.rows.map Prod.fst).toFinset := by
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨(n,tau n),w88 hn hb,rfl⟩
    rw [w89] at h
    simpa using h
  · intro hlisted
    have h : n∈(w29.table.rows.map Prod.fst).toFinset := by rw [w89]; simpa
    obtain ⟨row,hrow,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨nr,d⟩ := row
    change nr=n at heq
    subst nr
    have corr := w18.correct w33 _ hrow
    refine ⟨corr.1,?_⟩
    intro j hj hjn
    by_contra! hd
    let S := {k : ℕ | 1≤k ∧ tau n<tau k}
    have hjS : j∈S := ⟨hj,hd⟩
    let m := sInf S
    have hm : m∈S := Nat.sInf_mem ⟨j,hjS⟩
    have hmj : m≤j := Nat.sInf_le hjS
    have hr : w1 m := by
      refine ⟨hm.1,?_⟩
      intro k hk hkm
      by_contra! high
      have hkn := (show tau n<tau m from hm.2).trans high
      exact (Nat.not_le_of_lt hkm) (Nat.sInf_le (show k∈S from ⟨hk,hkn⟩))
    have hmr := w88 hr (by omega)
    have checks := List.all_eq_true.mp w90 _ hmr
    simp only [Bool.and_eq_true] at checks
    have cmp := of_decide_eq_true (List.all_eq_true.mp checks.2 _ hrow)
    have hd' : tau m≤d := cmp (by change m≤n; omega)
    have hstrict : tau n<tau m := hm.2
    change 0<n ∧ tau n=d at corr
    omega




noncomputable def w92 (n : ℕ) : ℕ := Nat.nth w1 (n-1)

private def w93 (i : ℕ) := w30.getD i 0

set_option maxRecDepth 8192 in
private theorem w94 : (List.range 152).all (fun i =>
    decide (w93 i ≤ 60540480 ∧ w93 i ∈ w30 ∧
       (w30.toFinset.filter (· < w93 i)).card=i)) = true := by decide +kernel

theorem w95 (i : ℕ) (hi : i<152) : Nat.nth w1 i = w93 i := by
  classical
  obtain ⟨hb,hm,hc⟩ := of_decide_eq_true (List.all_eq_true.mp w94 i (List.mem_range.mpr hi))
  have hpred : w1 (w93 i) := (w91 hb).2 hm
  let x := w93 i
  have eqset : (Finset.range x).filter w1 = w30.toFinset.filter (· < x) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
    constructor
    · rintro ⟨hj,hr⟩
      exact ⟨(w91 (by change j≤60540480; change j<w93 i at hj; omega)).1 hr,hj⟩
    · rintro ⟨hj,lt⟩
      exact ⟨lt,(w91 (by change j≤60540480; change j<w93 i at lt; omega)).2 hj⟩
  have hcount : Nat.count w1 x = i := by rw [Nat.count_eq_card_filter_range,eqset]; exact hc
  calc
    Nat.nth w1 i = Nat.nth w1 (Nat.count w1 x) := congrArg (Nat.nth w1) hcount.symm
    _ = w93 i := Nat.nth_count hpred

private def w96 (i : ℕ) : ℕ := if w30.contains (w93 (i+1)-w93 i) then 1 else 2

set_option maxRecDepth 8192 in
private theorem w97 : (List.range 150).all (fun i =>
    decide (0<w96 i ∧ i+w96 i<152 ∧
      w93 (i+w96 i)-w93 i ≤ 60540480 ∧
      w93 (i+w96 i)-w93 i ∈ w30)) = true := by decide +kernel

theorem first_zero :
    (∀ n : ℕ, 1≤n → n<151 → ∃ k : ℕ, 1≤k ∧ w1 (w92 (n+k)-w92 n)) ∧
      ∀ k : ℕ, 1≤k → ¬w1 (w92 (151+k)-w92 151) := by
  constructor
  · intro n hn htop
    let i := n-1
    have hi : i<150 := by dsimp [i]; omega
    obtain ⟨hk,ht,hb,hm⟩ := of_decide_eq_true (List.all_eq_true.mp w97 i (List.mem_range.mpr hi))
    refine ⟨w96 i,hk,?_⟩
    have hj : n+w96 i-1=i+w96 i := by dsimp [i]; omega
    change w1 (Nat.nth w1 (n+w96 i-1) - Nat.nth w1 i)
    rw [hj,w95 _ ht,w95 i (by omega)]
    exact (w91 hb).2 hm
  · intro k hk hw
    have base : w92 151 = 56548800 := by
      change Nat.nth w1 150 = _
      rw [w95 150 (by decide)]
      decide
    rw [base] at hw
    let y := w92 (151+k)
    have hd : w1 (y-56548800) := hw
    have hygt : 56548800<y := by have := hd.1; omega
    have hr : y∈insert 0 (Set.ofPred w1) :=
      Nat.range_nth_subset ⟨151+k-1,rfl⟩
    have hy : w1 y := by rcases hr with hz|yes; exact (by change y=0 at hz; omega); exact yes
    apply w50 hd
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hygt)]

end A272901Certificate

theorem OMA.solution : type_of% @OMA.S_oeis_a272901.main := by
  exact A272901Certificate.first_zero
