import Research.PrimePolynomialRange

namespace FibonacciQuarticDirections
open PocklingtonBlocks
set_option maxRecDepth 8192

private theorem factor0 : Nat.Prime 2 := by norm_num

private theorem factor1 : Nat.Prime 3 := by norm_num

private theorem factor2 : Nat.Prime 5 := by norm_num

private theorem factor3 : Nat.Prime 7 := by norm_num

private theorem factor4 : Nat.Prime 23 := by norm_num

private theorem factor5 : Nat.Prime 269 := by norm_num

private theorem factor6 : Nat.Prime 9343 := by norm_num

private theorem factor7 : Nat.Prime 12689 := by norm_num

private theorem factor8 : Nat.Prime 786719 :=
  pk _ 2 20 [(12689,1)] ⟨factor7, trivial⟩ (by decide +kernel)

private theorem factor9 : Nat.Prime 6293753 :=
  pk _ 2 23 [(786719,1)] ⟨factor8, trivial⟩ (by decide +kernel)

private theorem factor10 : Nat.Prime 10495801 :=
  pk _ 2 24 [(7,3), (5,2)] ⟨factor3, factor2, trivial⟩ (by decide +kernel)

private theorem factor11 : Nat.Prime 12587507 :=
  pk _ 2 24 [(6293753,1)] ⟨factor9, trivial⟩ (by decide +kernel)

private theorem factor12 : Nat.Prime 37110397 :=
  pk _ 2 26 [(9343,1)] ⟨factor6, trivial⟩ (by decide +kernel)

private theorem factor13 : Nat.Prime 10783342081 :=
  pk _ 11 34 [(2,9), (3,4), (23,1)] ⟨factor0, factor1, factor4, trivial⟩ (by decide +kernel)

private theorem factor14 : Nat.Prime 1066737847220321 :=
  pk _ 2 50 [(12587507,1), (269,1)] ⟨factor11, factor5, trivial⟩ (by decide +kernel)

private theorem factor15 : Nat.Prime 1558013367771989 :=
  pk _ 2 51 [(37110397,1), (10495801,1)] ⟨factor12, factor10, trivial⟩ (by decide +kernel)

private theorem factor16 : Nat.Prime 66932254279484647441 :=
  pk _ 2 66 [(1558013367771989,1)] ⟨factor15, trivial⟩ (by decide +kernel)

private theorem factor17 : Nat.Prime 475420437734698220747368027166749382927701417016557193662268716376935476241 :=
  pk _ 2 249 [(66932254279484647441,1), (1066737847220321,1), (10783342081,1)] ⟨factor16, factor14, factor13, trivial⟩ (by decide +kernel)

private theorem value359 : Nat.fib 359 = 475420437734698220747368027166749382927701417016557193662268716376935476241 := by
  rw [←Nat.fastFib_eq]
  decide +kernel

/-- The first layer at index 359 has no recipient forced by either saturated
small row and no recipient whose successor pays 359. -/
theorem exceptional_index_359 : Nat.Prime 359 ∧ 359%40=39 ∧
    ∀ q : ℕ, q.Prime → q ∣ Nat.fib 359 → q%3=1 ∧ q%5=1 ∧ ¬359 ∣ q+1 := by
  refine ⟨by norm_num,by decide,?_⟩
  intro q qp hd
  rw [value359] at hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qp factor17).mp hd
  decide +kernel


private theorem aux0 : Nat.Prime 61 := by norm_num

private theorem aux1 : Nat.Prime 71 := by norm_num

private theorem aux2 : Nat.Prime 167 := by norm_num

private theorem aux3 : Nat.Prime 857 := by norm_num

private theorem aux4 : Nat.Prime 1933 := by norm_num

private theorem aux5 : Nat.Prime 2441 := by norm_num

private theorem aux6 : Nat.Prime 25679 := by norm_num

private theorem aux7 : Nat.Prime 27689 := by norm_num

private theorem aux8 : Nat.Prime 855709 :=
  pk _ 2 20 [(167,1), (61,1)] ⟨aux2, aux0, trivial⟩ (by decide +kernel)

private theorem aux9 : Nat.Prime 3285739 :=
  pk _ 2 22 [(857,1), (71,1)] ⟨aux3, aux1, trivial⟩ (by decide +kernel)

private theorem aux10 : Nat.Prime 10268509 :=
  pk _ 2 24 [(855709,1)] ⟨aux8, trivial⟩ (by decide +kernel)

private theorem aux11 : Nat.Prime 13142957 :=
  pk _ 2 24 [(3285739,1)] ⟨aux9, trivial⟩ (by decide +kernel)

private theorem aux12 : Nat.Prime 102685091 :=
  pk _ 2 27 [(10268509,1)] ⟨aux10, trivial⟩ (by decide +kernel)

private theorem aux13 : Nat.Prime 128086853 :=
  pk _ 2 27 [(25679,1)] ⟨aux6, trivial⟩ (by decide +kernel)

private theorem aux14 : Nat.Prime 9098882291 :=
  pk _ 2 34 [(27689,1), (1933,1)] ⟨aux7, aux4, trivial⟩ (by decide +kernel)

private theorem aux15 : Nat.Prime 86270369749 :=
  pk _ 2 37 [(13142957,1)] ⟨aux11, trivial⟩ (by decide +kernel)

private theorem aux16 : Nat.Prime 913897309901 :=
  pk _ 2 40 [(102685091,1)] ⟨aux12, trivial⟩ (by decide +kernel)

private theorem aux17 : Nat.Prime 10352444369881 :=
  pk _ 2 44 [(86270369749,1)] ⟨aux15, trivial⟩ (by decide +kernel)

private theorem aux18 : Nat.Prime 22549039789436761 :=
  pk _ 2 55 [(128086853,1), (2441,1)] ⟨aux13, aux5, trivial⟩ (by decide +kernel)

private theorem aux19 : Nat.Prime 52071310633903383119302043 :=
  pk _ 2 86 [(913897309901,1), (9098882291,1)] ⟨aux16, aux14, trivial⟩ (by decide +kernel)

private theorem aux20 : Nat.Prime 933128260357191866016576729824628646795533574368147121 :=
  pk _ 2 180 [(52071310633903383119302043,1), (10352444369881,1)] ⟨aux19, aux17, trivial⟩ (by decide +kernel)

private theorem aux21 : Nat.Prime 6739186920803265614957031883697659179203377710188055950713785648173917099 :=
  pk _ 2 242 [(933128260357191866016576729824628646795533574368147121,1)] ⟨aux20, trivial⟩ (by decide +kernel)

private theorem aux22 : Nat.Prime 328792770033407217010703690963907365042419846256069880325038851644080464979058023681974147 :=
  pk _ 2 298 [(6739186920803265614957031883697659179203377710188055950713785648173917099,1)] ⟨aux21, trivial⟩ (by decide +kernel)

private theorem aux23 : Nat.Prime 7924260338249897814387874961831521898043662495998915398786511743717305296031093891098279396811260320046888441 :=
  pk _ 2 362 [(328792770033407217010703690963907365042419846256069880325038851644080464979058023681974147,1)] ⟨aux22, trivial⟩ (by decide +kernel)

private theorem value601 : Nat.fib 601 = 22549039789436761*7924260338249897814387874961831521898043662495998915398786511743717305296031093891098279396811260320046888441 := by
  rw [←Nat.fastFib_eq]
  decide +kernel

/-- Both prime factors of the first layer at 601 avoid the two saturated rows
and neither successor is divisible by 601. -/
theorem exceptional_index_601 : Nat.Prime 601 ∧ 601%40=1 ∧
    ∀ r : ℕ, r.Prime → r ∣ Nat.fib 601 → r%3=1 ∧ r%5=1 ∧ ¬601 ∣ r+1 := by
  refine ⟨by norm_num,by decide,?_⟩
  intro r prime hd
  rw [value601] at hd
  rcases prime.dvd_mul.mp hd with left|right
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime aux18).mp left
    decide +kernel
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime aux23).mp right
    decide +kernel


/-- The separate simple prime seven detects a recipient at each of these two
exceptional first layers. The known row of 223 already supplies that seven. -/
theorem seven_recovers_examples {l : ℕ} (index : l=359 ∨ l=601) :
    ∃ q : ℕ, q.Prime ∧ 223<q ∧ q∣l.fib ∧ q%7=6 := by
  rcases index with rfl|rfl
  · rw [value359]
    exact ⟨_,factor17,by decide,dvd_refl _,by decide⟩
  · rw [value601]
    exact ⟨_,aux18,by decide,dvd_mul_right ..,by decide⟩

end FibonacciQuarticDirections

#print axioms FibonacciQuarticDirections.exceptional_index_359
#print axioms FibonacciQuarticDirections.exceptional_index_601
#print axioms FibonacciQuarticDirections.seven_recovers_examples
