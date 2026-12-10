import OMAReductions.R_oeis_a097588_R1_H2_R1

/-!
# Lesser Fortunate witnesses up to 100

For each prime `p` between 7 and 100, the proof exhibits a prime `p < q < 8*p`
such that the primorial of `p` minus `q` is prime.
The finite interval comes from AaronChapman's reduction of the OMA form
of Pierre Cami's conjecture (OEIS A097588). The primality certificates use
the Lucas criterion and certified binary modular exponentiation.
-/

namespace LesserFortunate

/-- One modular square, optionally followed by multiplying by the base. -/
def step (p a bit : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 =>
    let sq := ((x+1)*(x+1)) % p
    if bit = 0 then sq else (sq*a) % p

def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,e => if e=0 then 1 else step p a (e%2) (power p a k (e/2))

theorem step_cast (p a bit x : ℕ) :
    (step p a bit x : ZMod p) =
      if bit=0 then (x : ZMod p)*(x : ZMod p) else (x : ZMod p)*(x : ZMod p)*(a : ZMod p) := by
  cases x <;> split <;> simp_all [step, Nat.cast_mul, ZMod.natCast_mod]

theorem power_cast (p a k e : ℕ) (he : e < 2^k) :
    (power p a k e : ZMod p) = (a : ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    subst e
    simp [power]
  | succ k ih =>
    by_cases hz : e=0
    · subst e
      simp [power]
    · have hh : e/2 < 2^k := by rw [pow_succ] at he; omega
      rw [power,if_neg hz,step_cast,ih (e/2) hh]
      split
      · rw [← pow_add]
        congr 1
        omega
      · rw [← pow_add, ← pow_succ]
        congr 1
        omega

inductive PrimeList : List ℕ → Prop
  | nil : PrimeList []
  | cons {r : ℕ} {l : List ℕ} (hr : r.Prime) (hl : PrimeList l) : PrimeList (r::l)

theorem PrimeList.mem_of_dvd {q : ℕ} (hq : q.Prime) {l : List ℕ}
    (hl : PrimeList l) (hd : q ∣ l.prod) : q ∈ l := by
  induction hl with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | @cons r l hr hl ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with d|d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hr).1 d))
    · exact List.mem_cons_of_mem _ (ih d)

theorem certify (p a : ℕ) (l : List ℕ) (prod : l.prod=p-1) (primes : PrimeList l)
    (bound : p-1 < 2^128) (one : (power p a 128 (p-1) : ZMod p)=1)
    (proper : l.all (fun q => decide ((power p a 128 ((p-1)/q) : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rwa [← power_cast p a 128 (p-1) bound]
  · intro q hq hd
    have mem := primes.mem_of_dvd hq (prod.symm ▸ hd)
    have h := of_decide_eq_true (List.all_eq_true.mp proper q mem)
    simpa only [power_cast p a 128 _ ((Nat.div_le_self _ _).trans_lt bound)] using h

end LesserFortunate

namespace LesserFortunate

theorem PrimeList.prime_of_mem {l : List ℕ} (hl : PrimeList l) {p : ℕ} (hp : p ∈ l) : p.Prime := by
  induction hl with
  | nil => simp at hp
  | cons h _ ih =>
    rcases List.mem_cons.mp hp with rfl|hmem
    · exact h
    · exact ih hmem

def certifiedValues : List ℕ := [199, 2297, 30013, 510481, 9699667, 223092827, 6469693189, 200560490057, 7420738134751, 304250263527163, 13082761331669941, 614889782588491343, 32589158477190044657, 1922760350154212638963, 117288381359406970983181, 7858321551080267055878989, 557940830126698960967415263, 40729680599249024150621323373, 3217644767340672907899084554047, 267064515689275851355624017992701, 23768741896345550770650537601358213, 2305567963945518424753102147331755759]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem values_prime : PrimeList certifiedValues := by
  have p1021 : Nat.Prime 1021 :=
    certify 1021 10 [2,2,3,5,17] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1063 : Nat.Prime 1063 :=
    certify 1063 3 [2,3,3,59] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1163 : Nat.Prime 1163 :=
    certify 1163 5 [2,7,83] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1193 : Nat.Prime 1193 :=
    certify 1193 3 [2,2,2,149] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1279 : Nat.Prime 1279 :=
    certify 1279 3 [2,3,3,71] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1283 : Nat.Prime 1283 :=
    certify 1283 2 [2,641] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1409 : Nat.Prime 1409 :=
    certify 1409 3 [2,2,2,2,2,2,2,11] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1447 : Nat.Prime 1447 :=
    certify 1447 3 [2,3,241] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1451 : Nat.Prime 1451 :=
    certify 1451 2 [2,5,5,29] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1613 : Nat.Prime 1613 :=
    certify 1613 3 [2,2,13,31] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1867 : Nat.Prime 1867 :=
    certify 1867 2 [2,3,311] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2113 : Nat.Prime 2113 :=
    certify 2113 5 [2,2,2,2,2,2,3,11] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2161 : Nat.Prime 2161 :=
    certify 2161 23 [2,2,2,2,3,3,3,5] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2239 : Nat.Prime 2239 :=
    certify 2239 3 [2,3,373] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2297 : Nat.Prime 2297 :=
    certify 2297 5 [2,2,2,7,41] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2383 : Nat.Prime 2383 :=
    certify 2383 5 [2,3,397] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2393 : Nat.Prime 2393 :=
    certify 2393 3 [2,2,2,13,23] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2399 : Nat.Prime 2399 :=
    certify 2399 11 [2,11,109] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2683 : Nat.Prime 2683 :=
    certify 2683 2 [2,3,3,149] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2753 : Nat.Prime 2753 :=
    certify 2753 3 [2,2,2,2,2,2,43] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2939 : Nat.Prime 2939 :=
    certify 2939 2 [2,13,113] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3109 : Nat.Prime 3109 :=
    certify 3109 6 [2,2,3,7,37] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3371 : Nat.Prime 3371 :=
    certify 3371 2 [2,5,337] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5119 : Nat.Prime 5119 :=
    certify 5119 3 [2,3,853] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5879 : Nat.Prime 5879 :=
    certify 5879 11 [2,2939] (by decide +kernel)
      (.cons (by decide +kernel) (.cons p2939 .nil))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6379 : Nat.Prime 6379 :=
    certify 6379 2 [2,3,1063] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1063 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8231 : Nat.Prime 8231 :=
    certify 8231 11 [2,5,823] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8273 : Nat.Prime 8273 :=
    certify 8273 3 [2,2,2,2,11,47] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8429 : Nat.Prime 8429 :=
    certify 8429 2 [2,2,7,7,43] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9227 : Nat.Prime 9227 :=
    certify 9227 2 [2,7,659] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9883 : Nat.Prime 9883 :=
    certify 9883 2 [2,3,3,3,3,61] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12967 : Nat.Prime 12967 :=
    certify 12967 3 [2,3,2161] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2161 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p15797 : Nat.Prime 15797 :=
    certify 15797 2 [2,2,11,359] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p18859 : Nat.Prime 18859 :=
    certify 18859 2 [2,3,7,449] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p19727 : Nat.Prime 19727 :=
    certify 19727 5 [2,7,1409] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1409 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p20857 : Nat.Prime 20857 :=
    certify 20857 10 [2,2,2,3,11,79] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p24697 : Nat.Prime 24697 :=
    certify 24697 5 [2,2,2,3,3,7,7,7] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p26113 : Nat.Prime 26113 :=
    certify 26113 7 [2,2,2,2,2,2,2,2,2,3,17] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p30013 : Nat.Prime 30013 :=
    certify 30013 2 [2,2,3,41,61] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p36451 : Nat.Prime 36451 :=
    certify 36451 7 [2,3,3,3,3,3,3,5,5] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p36767 : Nat.Prime 36767 :=
    certify 36767 5 [2,31,593] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p38287 : Nat.Prime 38287 :=
    certify 38287 7 [2,3,3,3,709] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p46103 : Nat.Prime 46103 :=
    certify 46103 10 [2,7,37,89] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p49639 : Nat.Prime 49639 :=
    certify 49639 3 [2,3,8273] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p8273 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p51907 : Nat.Prime 51907 :=
    certify 51907 11 [2,3,41,211] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p53887 : Nat.Prime 53887 :=
    certify 53887 3 [2,3,7,1283] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1283 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p60943 : Nat.Prime 60943 :=
    certify 60943 5 [2,3,7,1451] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1451 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p72547 : Nat.Prime 72547 :=
    certify 72547 2 [2,3,107,113] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p76157 : Nat.Prime 76157 :=
    certify 76157 2 [2,2,79,241] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p78569 : Nat.Prime 78569 :=
    certify 78569 3 [2,2,2,7,23,61] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p128099 : Nat.Prime 128099 :=
    certify 128099 2 [2,19,3371] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p3371 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p150041 : Nat.Prime 150041 :=
    certify 150041 3 [2,2,2,5,11,11,31] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p182309 : Nat.Prime 182309 :=
    certify 182309 2 [2,2,7,17,383] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p223403 : Nat.Prime 223403 :=
    certify 223403 2 [2,19,5879] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p5879 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p307091 : Nat.Prime 307091 :=
    certify 307091 2 [2,5,7,41,107] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p369983 : Nat.Prime 369983 :=
    certify 369983 5 [2,29,6379] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p6379 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p487831 : Nat.Prime 487831 :=
    certify 487831 3 [2,3,5,7,23,101] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p510481 : Nat.Prime 510481 :=
    certify 510481 14 [2,2,2,2,3,3,5,709] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p570511 : Nat.Prime 570511 :=
    certify 570511 3 [2,3,3,3,5,2113] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2113 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p659693 : Nat.Prime 659693 :=
    certify 659693 3 [2,2,11,11,29,47] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1074259 : Nat.Prime 1074259 :=
    certify 1074259 2 [2,3,3,37,1613] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1613 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1616611 : Nat.Prime 1616611 :=
    certify 1616611 3 [2,3,5,53887] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p53887 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1690097 : Nat.Prime 1690097 :=
    certify 1690097 3 [2,2,2,2,73,1447] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1447 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2377699 : Nat.Prime 2377699 :=
    certify 2377699 3 [2,3,19,20857] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p20857 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2549381 : Nat.Prime 2549381 :=
    certify 2549381 2 [2,2,5,41,3109] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p3109 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2663527 : Nat.Prime 2663527 :=
    certify 2663527 5 [2,3,17,26113] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p26113 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6475057 : Nat.Prime 6475057 :=
    certify 6475057 5 [2,2,2,2,3,7,7,2753] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2753 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9699667 : Nat.Prime 9699667 :=
    certify 9699667 2 [2,3,1616611] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1616611 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10140583 : Nat.Prime 10140583 :=
    certify 10140583 5 [2,3,1690097] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1690097 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10654109 : Nat.Prime 10654109 :=
    certify 10654109 2 [2,2,2663527] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2663527 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11126029 : Nat.Prime 11126029 :=
    certify 11126029 7 [2,2,3,47,19727] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p19727 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12551243 : Nat.Prime 12551243 :=
    certify 12551243 2 [2,11,570511] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p570511 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14573989 : Nat.Prime 14573989 :=
    certify 14573989 2 [2,2,3,3,11,13,19,149] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p21308219 : Nat.Prime 21308219 :=
    certify 21308219 2 [2,10654109] (by decide +kernel)
      (.cons (by decide +kernel) (.cons p10654109 .nil))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p32577317 : Nat.Prime 32577317 :=
    certify 32577317 2 [2,2,37,43,5119] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p5119 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p77020157 : Nat.Prime 77020157 :=
    certify 77020157 2 [2,2,1021,18859] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1021 (.cons p18859 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p120652253 : Nat.Prime 120652253 :=
    certify 120652253 2 [2,2,7,467,9227] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p9227 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p133512349 : Nat.Prime 133512349 :=
    certify 133512349 2 [2,2,3,11126029] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p11126029 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p154598711 : Nat.Prime 154598711 :=
    certify 154598711 11 [2,5,7,29,76157] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p76157 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p207246511 : Nat.Prime 207246511 :=
    certify 207246511 12 [2,3,3,5,233,9883] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p9883 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p223092827 : Nat.Prime 223092827 :=
    certify 223092827 2 [2,11,10140583] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p10140583 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p243516047 : Nat.Prime 243516047 :=
    certify 243516047 5 [2,19,139,46103] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p46103 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p277521697 : Nat.Prime 277521697 :=
    certify 277521697 5 [2,2,2,2,2,3,3,61,15797] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p15797 .nil)))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p538367569 : Nat.Prime 538367569 :=
    certify 538367569 7 [2,2,2,2,3,43,109,2393] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2393 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1175572927 : Nat.Prime 1175572927 :=
    certify 1175572927 5 [2,3,3,3,3,11,659693] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p659693 .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1236789689 : Nat.Prime 1236789689 :=
    certify 1236789689 3 [2,2,2,154598711] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p154598711 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2072465111 : Nat.Prime 2072465111 :=
    certify 2072465111 39 [2,5,207246511] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p207246511 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2775216971 : Nat.Prime 2775216971 :=
    certify 2775216971 2 [2,5,277521697] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p277521697 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3622397231 : Nat.Prime 3622397231 :=
    certify 3622397231 19 [2,5,17,21308219] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p21308219 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4956193961 : Nat.Prime 4956193961 :=
    certify 4956193961 3 [2,2,2,5,29,173,24697] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p24697 .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6469693189 : Nat.Prime 6469693189 :=
    certify 6469693189 2 [2,2,3,7,77020157] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p77020157 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7825414747 : Nat.Prime 7825414747 :=
    certify 7825414747 5 [2,3,19,1867,36767] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1867 (.cons p36767 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9894317513 : Nat.Prime 9894317513 :=
    certify 9894317513 3 [2,2,2,1236789689] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1236789689 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10770976471 : Nat.Prime 10770976471 :=
    certify 10770976471 3 [2,3,5,151,2377699] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2377699 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13180345721 : Nat.Prime 13180345721 :=
    certify 13180345721 3 [2,2,2,5,29,37,307091] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p307091 .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p17784811049 : Nat.Prime 17784811049 :=
    certify 17784811049 3 [2,2,2,173,991,12967] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p12967 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p20507832817 : Nat.Prime 20507832817 :=
    certify 20507832817 5 [2,2,2,2,3,8231,51907] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p8231 (.cons p51907 .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p70975326431 : Nat.Prime 70975326431 :=
    certify 70975326431 7 [2,5,487,14573989] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p14573989 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p179181545069 : Nat.Prime 179181545069 :=
    certify 179181545069 2 [2,2,43,83,12551243] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p12551243 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p200560490057 : Nat.Prime 200560490057 :=
    certify 200560490057 3 [2,2,2,293,383,223403] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p223403 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p263606914421 : Nat.Prime 263606914421 :=
    certify 263606914421 2 [2,2,5,13180345721] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p13180345721 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7420738134751 : Nat.Prime 7420738134751 :=
    certify 7420738134751 6 [2,3,5,5,5,9894317513] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p9894317513 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p40034821845653 : Nat.Prime 40034821845653 :=
    certify 40034821845653 2 [2,2,1279,7825414747] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1279 (.cons p7825414747 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p304250263527163 : Nat.Prime 304250263527163 :=
    certify 304250263527163 2 [2,3,283,179181545069] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p179181545069 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p976404377211671 : Nat.Prime 976404377211671 :=
    certify 976404377211671 11 [2,5,11,36451,243516047] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p36451 (.cons p243516047 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1605531671612689 : Nat.Prime 1605531671612689 :=
    certify 1605531671612689 11 [2,2,2,2,3,37,769,1175572927] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1175572927 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13082761331669941 : Nat.Prime 13082761331669941 :=
    certify 13082761331669941 10 [2,2,3,5,78569,2775216971] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p78569 (.cons p2775216971 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p19528087544233421 : Nat.Prime 19528087544233421 :=
    certify 19528087544233421 3 [2,2,5,976404377211671] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p976404377211671 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p614889782588491343 : Nat.Prime 614889782588491343 :=
    certify 614889782588491343 5 [2,17,743,182309,133512349] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p182309 (.cons p133512349 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p32589158477190044657 : Nat.Prime 32589158477190044657 :=
    certify 32589158477190044657 3 [2,2,2,2,37,59,79,2383,4956193961] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2383 (.cons p4956193961 .nil)))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p474901944463585620967 : Nat.Prime 474901944463585620967 :=
    certify 474901944463585620967 3 [2,3,883,2239,40034821845653] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2239 (.cons p40034821845653 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1922760350154212638963 : Nat.Prime 1922760350154212638963 :=
    certify 1922760350154212638963 2 [2,3,8429,72547,487831,1074259] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p8429 (.cons p72547 (.cons p487831 (.cons p1074259 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2849411666781513725803 : Nat.Prime 2849411666781513725803 :=
    certify 2849411666781513725803 5 [2,3,474901944463585620967] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p474901944463585620967 .nil)))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p105064196425807793860519 : Nat.Prime 105064196425807793860519 :=
    certify 105064196425807793860519 6 [2,3,7,128099,19528087544233421] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p128099 (.cons p19528087544233421 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p113976466671260549032121 : Nat.Prime 113976466671260549032121 :=
    certify 113976466671260549032121 3 [2,2,2,5,2849411666781513725803] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2849411666781513725803 .nil)))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p117288381359406970983181 : Nat.Prime 117288381359406970983181 :=
    certify 117288381359406970983181 6 [2,2,3,5,369983,2549381,2072465111] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p369983 (.cons p2549381 (.cons p2072465111 .nil)))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7858321551080267055878989 : Nat.Prime 7858321551080267055878989 :=
    certify 7858321551080267055878989 2 [2,2,3,3,17,1163,538367569,20507832817] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1163 (.cons p538367569 (.cons p20507832817 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p211352101685086935229205459 : Nat.Prime 211352101685086935229205459 :=
    certify 211352101685086935229205459 2 [2,7,13,409,10770976471,263606914421] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p10770976471 (.cons p263606914421 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p557940830126698960967415263 : Nat.Prime 557940830126698960967415263 :=
    certify 557940830126698960967415263 5 [2,32577317,120652253,70975326431] (by decide +kernel)
      (.cons (by decide +kernel) (.cons p32577317 (.cons p120652253 (.cons p70975326431 .nil))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p40729680599249024150621323373 : Nat.Prime 40729680599249024150621323373 :=
    certify 40729680599249024150621323373 2 [2,2,7,853,1193,60943,6475057,3622397231] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1193 (.cons p60943 (.cons p6475057 (.cons p3622397231 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p890215052297586171185413393309 : Nat.Prime 890215052297586171185413393309 :=
    certify 890215052297586171185413393309 2 [2,2,3,3,3,3,13,211352101685086935229205459] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p211352101685086935229205459 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3217644767340672907899084554047 : Nat.Prime 3217644767340672907899084554047 :=
    certify 3217644767340672907899084554047 3 [2,3,7,2683,17784811049,1605531671612689] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p2683 (.cons p17784811049 (.cons p1605531671612689 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p267064515689275851355624017992701 : Nat.Prime 267064515689275851355624017992701 :=
    certify 267064515689275851355624017992701 6 [2,2,3,5,5,890215052297586171185413393309] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p890215052297586171185413393309 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p23768741896345550770650537601358213 : Nat.Prime 23768741896345550770650537601358213 :=
    certify 23768741896345550770650537601358213 2 [2,2,7,49639,150041,113976466671260549032121] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p49639 (.cons p150041 (.cons p113976466671260549032121 .nil))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2305567963945518424753102147331755759 : Nat.Prime 2305567963945518424753102147331755759 :=
    certify 2305567963945518424753102147331755759 3 [2,3,3,13,1021,2399,38287,105064196425807793860519] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons p1021 (.cons p2399 (.cons p38287 (.cons p105064196425807793860519 .nil))))))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (.cons (by decide +kernel) (.cons p2297 (.cons p30013 (.cons p510481 (.cons p9699667 (.cons p223092827 (.cons p6469693189 (.cons p200560490057 (.cons p7420738134751 (.cons p304250263527163 (.cons p13082761331669941 (.cons p614889782588491343 (.cons p32589158477190044657 (.cons p1922760350154212638963 (.cons p117288381359406970983181 (.cons p7858321551080267055878989 (.cons p557940830126698960967415263 (.cons p40729680599249024150621323373 (.cons p3217644767340672907899084554047 (.cons p267064515689275851355624017992701 (.cons p23768741896345550770650537601358213 (.cons p2305567963945518424753102147331755759 .nil))))))))))))))))))))))

theorem witness (p : ℕ) (hp : p.Prime) (lo : 7 ≤ p) (hi : p ≤ 100) :
    ∃ q : ℕ, p < q ∧ q < 8*p ∧ q.Prime ∧ (primorial p-q).Prime := by
  have enum : ∀ i : Fin 101, i.val.Prime → 7 ≤ i.val → i.val ∈ ([7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ) := by decide +kernel
  have mem := enum ⟨p,by omega⟩ hp lo
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨11, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 7 - 11 = 199 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨13, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 11 - 13 = 2297 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨17, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 13 - 17 = 30013 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨29, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 17 - 29 = 510481 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨23, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 19 - 23 = 9699667 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨43, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 23 - 43 = 223092827 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨41, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 29 - 41 = 6469693189 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨73, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 31 - 73 = 200560490057 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨59, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 37 - 59 = 7420738134751 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨47, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 41 - 47 = 304250263527163 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨89, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 43 - 89 = 13082761331669941 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨67, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 47 - 67 = 614889782588491343 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨73, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 53 - 73 = 32589158477190044657 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨107, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 59 - 107 = 1922760350154212638963 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨89, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 61 - 89 = 117288381359406970983181 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨101, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 67 - 101 = 7858321551080267055878989 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨127, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 71 - 127 = 557940830126698960967415263 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨97, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 73 - 97 = 40729680599249024150621323373 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨83, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 79 - 83 = 3217644767340672907899084554047 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨89, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 83 - 89 = 267064515689275851355624017992701 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨97, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 89 - 97 = 23768741896345550770650537601358213 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)
  · refine ⟨311, by decide, by decide, by decide +kernel, ?_⟩
    rw [show primorial 97 - 311 = 2305567963945518424753102147331755759 by decide +kernel]
    exact values_prime.prime_of_mem (by decide +kernel)

end LesserFortunate

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1.H1 := by
  intro p hp lo hi
  obtain ⟨q,above,below,hq,hc⟩ := LesserFortunate.witness p hp lo hi
  refine ⟨q, by omega, below, hq, above, ?_⟩
  intro r hr _ hs hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr hc).mp hd
  rw [← eq] at hs
  nlinarith [hr.two_le]
