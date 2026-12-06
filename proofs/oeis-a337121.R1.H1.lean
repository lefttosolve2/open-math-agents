import OMAReductions.R_oeis_a337121_R1
import Mathlib

open OMA.S_oeis_a337121 in
lemma nextPrime_eq (a b : ℕ) (hb : b.Prime) (hab : a < b) (hbd : b < 2 * a + 2)
    (hgap : ∀ q, a < q → q < b → ¬ q.Prime) : nextPrime a = b := by
  unfold nextPrime
  have : (List.range (2 * a + 2)).find? (fun q => decide (a < q ∧ Nat.Prime q)) = some b := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hab, hb], b, by simpa using hbd, by simp, ?_⟩
    intro j hj
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_and]
    intro h1
    exact hgap j h1 (by simpa using hj)
  rw [this]; rfl

open OMA.S_oeis_a337121 in
lemma pr_step (m a b : ℕ) (hm : 1 ≤ m) (h : pr m = a) (hb : nextPrime a = b) : pr (m + 1) = b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show pr (k + 1 + 1) = nextPrime (pr (k + 1)) from rfl, h, hb]

open OMA.S_oeis_a337121 in
lemma pr1 : pr 1 = 2 := rfl

open OMA.S_oeis_a337121 in
lemma pr2 : pr 2 = 3 := by
  have := pr_step 1 2 3 (by norm_num) pr1 (nextPrime_eq 2 3 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr3 : pr 3 = 5 := by
  have := pr_step 2 3 5 (by norm_num) pr2 (nextPrime_eq 3 5 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr4 : pr 4 = 7 := by
  have := pr_step 3 5 7 (by norm_num) pr3 (nextPrime_eq 5 7 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr5 : pr 5 = 11 := by
  have := pr_step 4 7 11 (by norm_num) pr4 (nextPrime_eq 7 11 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr6 : pr 6 = 13 := by
  have := pr_step 5 11 13 (by norm_num) pr5 (nextPrime_eq 11 13 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr7 : pr 7 = 17 := by
  have := pr_step 6 13 17 (by norm_num) pr6 (nextPrime_eq 13 17 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr8 : pr 8 = 19 := by
  have := pr_step 7 17 19 (by norm_num) pr7 (nextPrime_eq 17 19 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr9 : pr 9 = 23 := by
  have := pr_step 8 19 23 (by norm_num) pr8 (nextPrime_eq 19 23 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr10 : pr 10 = 29 := by
  have := pr_step 9 23 29 (by norm_num) pr9 (nextPrime_eq 23 29 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr11 : pr 11 = 31 := by
  have := pr_step 10 29 31 (by norm_num) pr10 (nextPrime_eq 29 31 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr12 : pr 12 = 37 := by
  have := pr_step 11 31 37 (by norm_num) pr11 (nextPrime_eq 31 37 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr13 : pr 13 = 41 := by
  have := pr_step 12 37 41 (by norm_num) pr12 (nextPrime_eq 37 41 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr14 : pr 14 = 43 := by
  have := pr_step 13 41 43 (by norm_num) pr13 (nextPrime_eq 41 43 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr15 : pr 15 = 47 := by
  have := pr_step 14 43 47 (by norm_num) pr14 (nextPrime_eq 43 47 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr16 : pr 16 = 53 := by
  have := pr_step 15 47 53 (by norm_num) pr15 (nextPrime_eq 47 53 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr17 : pr 17 = 59 := by
  have := pr_step 16 53 59 (by norm_num) pr16 (nextPrime_eq 53 59 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr18 : pr 18 = 61 := by
  have := pr_step 17 59 61 (by norm_num) pr17 (nextPrime_eq 59 61 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr19 : pr 19 = 67 := by
  have := pr_step 18 61 67 (by norm_num) pr18 (nextPrime_eq 61 67 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr20 : pr 20 = 71 := by
  have := pr_step 19 67 71 (by norm_num) pr19 (nextPrime_eq 67 71 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr21 : pr 21 = 73 := by
  have := pr_step 20 71 73 (by norm_num) pr20 (nextPrime_eq 71 73 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr22 : pr 22 = 79 := by
  have := pr_step 21 73 79 (by norm_num) pr21 (nextPrime_eq 73 79 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr23 : pr 23 = 83 := by
  have := pr_step 22 79 83 (by norm_num) pr22 (nextPrime_eq 79 83 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr24 : pr 24 = 89 := by
  have := pr_step 23 83 89 (by norm_num) pr23 (nextPrime_eq 83 89 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr25 : pr 25 = 97 := by
  have := pr_step 24 89 97 (by norm_num) pr24 (nextPrime_eq 89 97 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr26 : pr 26 = 101 := by
  have := pr_step 25 97 101 (by norm_num) pr25 (nextPrime_eq 97 101 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr27 : pr 27 = 103 := by
  have := pr_step 26 101 103 (by norm_num) pr26 (nextPrime_eq 101 103 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr28 : pr 28 = 107 := by
  have := pr_step 27 103 107 (by norm_num) pr27 (nextPrime_eq 103 107 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr29 : pr 29 = 109 := by
  have := pr_step 28 107 109 (by norm_num) pr28 (nextPrime_eq 107 109 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr30 : pr 30 = 113 := by
  have := pr_step 29 109 113 (by norm_num) pr29 (nextPrime_eq 109 113 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr31 : pr 31 = 127 := by
  have := pr_step 30 113 127 (by norm_num) pr30 (nextPrime_eq 113 127 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr32 : pr 32 = 131 := by
  have := pr_step 31 127 131 (by norm_num) pr31 (nextPrime_eq 127 131 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr33 : pr 33 = 137 := by
  have := pr_step 32 131 137 (by norm_num) pr32 (nextPrime_eq 131 137 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr34 : pr 34 = 139 := by
  have := pr_step 33 137 139 (by norm_num) pr33 (nextPrime_eq 137 139 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr35 : pr 35 = 149 := by
  have := pr_step 34 139 149 (by norm_num) pr34 (nextPrime_eq 139 149 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr36 : pr 36 = 151 := by
  have := pr_step 35 149 151 (by norm_num) pr35 (nextPrime_eq 149 151 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr37 : pr 37 = 157 := by
  have := pr_step 36 151 157 (by norm_num) pr36 (nextPrime_eq 151 157 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr38 : pr 38 = 163 := by
  have := pr_step 37 157 163 (by norm_num) pr37 (nextPrime_eq 157 163 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr39 : pr 39 = 167 := by
  have := pr_step 38 163 167 (by norm_num) pr38 (nextPrime_eq 163 167 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr40 : pr 40 = 173 := by
  have := pr_step 39 167 173 (by norm_num) pr39 (nextPrime_eq 167 173 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr41 : pr 41 = 179 := by
  have := pr_step 40 173 179 (by norm_num) pr40 (nextPrime_eq 173 179 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr42 : pr 42 = 181 := by
  have := pr_step 41 179 181 (by norm_num) pr41 (nextPrime_eq 179 181 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr43 : pr 43 = 191 := by
  have := pr_step 42 181 191 (by norm_num) pr42 (nextPrime_eq 181 191 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr44 : pr 44 = 193 := by
  have := pr_step 43 191 193 (by norm_num) pr43 (nextPrime_eq 191 193 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr45 : pr 45 = 197 := by
  have := pr_step 44 193 197 (by norm_num) pr44 (nextPrime_eq 193 197 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr46 : pr 46 = 199 := by
  have := pr_step 45 197 199 (by norm_num) pr45 (nextPrime_eq 197 199 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr47 : pr 47 = 211 := by
  have := pr_step 46 199 211 (by norm_num) pr46 (nextPrime_eq 199 211 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr48 : pr 48 = 223 := by
  have := pr_step 47 211 223 (by norm_num) pr47 (nextPrime_eq 211 223 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr49 : pr 49 = 227 := by
  have := pr_step 48 223 227 (by norm_num) pr48 (nextPrime_eq 223 227 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr50 : pr 50 = 229 := by
  have := pr_step 49 227 229 (by norm_num) pr49 (nextPrime_eq 227 229 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr51 : pr 51 = 233 := by
  have := pr_step 50 229 233 (by norm_num) pr50 (nextPrime_eq 229 233 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr52 : pr 52 = 239 := by
  have := pr_step 51 233 239 (by norm_num) pr51 (nextPrime_eq 233 239 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr53 : pr 53 = 241 := by
  have := pr_step 52 239 241 (by norm_num) pr52 (nextPrime_eq 239 241 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr54 : pr 54 = 251 := by
  have := pr_step 53 241 251 (by norm_num) pr53 (nextPrime_eq 241 251 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr55 : pr 55 = 257 := by
  have := pr_step 54 251 257 (by norm_num) pr54 (nextPrime_eq 251 257 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr56 : pr 56 = 263 := by
  have := pr_step 55 257 263 (by norm_num) pr55 (nextPrime_eq 257 263 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr57 : pr 57 = 269 := by
  have := pr_step 56 263 269 (by norm_num) pr56 (nextPrime_eq 263 269 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr58 : pr 58 = 271 := by
  have := pr_step 57 269 271 (by norm_num) pr57 (nextPrime_eq 269 271 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr59 : pr 59 = 277 := by
  have := pr_step 58 271 277 (by norm_num) pr58 (nextPrime_eq 271 277 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr60 : pr 60 = 281 := by
  have := pr_step 59 277 281 (by norm_num) pr59 (nextPrime_eq 277 281 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr61 : pr 61 = 283 := by
  have := pr_step 60 281 283 (by norm_num) pr60 (nextPrime_eq 281 283 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr62 : pr 62 = 293 := by
  have := pr_step 61 283 293 (by norm_num) pr61 (nextPrime_eq 283 293 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr63 : pr 63 = 307 := by
  have := pr_step 62 293 307 (by norm_num) pr62 (nextPrime_eq 293 307 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr64 : pr 64 = 311 := by
  have := pr_step 63 307 311 (by norm_num) pr63 (nextPrime_eq 307 311 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr65 : pr 65 = 313 := by
  have := pr_step 64 311 313 (by norm_num) pr64 (nextPrime_eq 311 313 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr66 : pr 66 = 317 := by
  have := pr_step 65 313 317 (by norm_num) pr65 (nextPrime_eq 313 317 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr67 : pr 67 = 331 := by
  have := pr_step 66 317 331 (by norm_num) pr66 (nextPrime_eq 317 331 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr68 : pr 68 = 337 := by
  have := pr_step 67 331 337 (by norm_num) pr67 (nextPrime_eq 331 337 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr69 : pr 69 = 347 := by
  have := pr_step 68 337 347 (by norm_num) pr68 (nextPrime_eq 337 347 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr70 : pr 70 = 349 := by
  have := pr_step 69 347 349 (by norm_num) pr69 (nextPrime_eq 347 349 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr71 : pr 71 = 353 := by
  have := pr_step 70 349 353 (by norm_num) pr70 (nextPrime_eq 349 353 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr72 : pr 72 = 359 := by
  have := pr_step 71 353 359 (by norm_num) pr71 (nextPrime_eq 353 359 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr73 : pr 73 = 367 := by
  have := pr_step 72 359 367 (by norm_num) pr72 (nextPrime_eq 359 367 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr74 : pr 74 = 373 := by
  have := pr_step 73 367 373 (by norm_num) pr73 (nextPrime_eq 367 373 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr75 : pr 75 = 379 := by
  have := pr_step 74 373 379 (by norm_num) pr74 (nextPrime_eq 373 379 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr76 : pr 76 = 383 := by
  have := pr_step 75 379 383 (by norm_num) pr75 (nextPrime_eq 379 383 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr77 : pr 77 = 389 := by
  have := pr_step 76 383 389 (by norm_num) pr76 (nextPrime_eq 383 389 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr78 : pr 78 = 397 := by
  have := pr_step 77 389 397 (by norm_num) pr77 (nextPrime_eq 389 397 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr79 : pr 79 = 401 := by
  have := pr_step 78 397 401 (by norm_num) pr78 (nextPrime_eq 397 401 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr80 : pr 80 = 409 := by
  have := pr_step 79 401 409 (by norm_num) pr79 (nextPrime_eq 401 409 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr81 : pr 81 = 419 := by
  have := pr_step 80 409 419 (by norm_num) pr80 (nextPrime_eq 409 419 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr82 : pr 82 = 421 := by
  have := pr_step 81 419 421 (by norm_num) pr81 (nextPrime_eq 419 421 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr83 : pr 83 = 431 := by
  have := pr_step 82 421 431 (by norm_num) pr82 (nextPrime_eq 421 431 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr84 : pr 84 = 433 := by
  have := pr_step 83 431 433 (by norm_num) pr83 (nextPrime_eq 431 433 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr85 : pr 85 = 439 := by
  have := pr_step 84 433 439 (by norm_num) pr84 (nextPrime_eq 433 439 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr86 : pr 86 = 443 := by
  have := pr_step 85 439 443 (by norm_num) pr85 (nextPrime_eq 439 443 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr87 : pr 87 = 449 := by
  have := pr_step 86 443 449 (by norm_num) pr86 (nextPrime_eq 443 449 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr88 : pr 88 = 457 := by
  have := pr_step 87 449 457 (by norm_num) pr87 (nextPrime_eq 449 457 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr89 : pr 89 = 461 := by
  have := pr_step 88 457 461 (by norm_num) pr88 (nextPrime_eq 457 461 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr90 : pr 90 = 463 := by
  have := pr_step 89 461 463 (by norm_num) pr89 (nextPrime_eq 461 463 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr91 : pr 91 = 467 := by
  have := pr_step 90 463 467 (by norm_num) pr90 (nextPrime_eq 463 467 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr92 : pr 92 = 479 := by
  have := pr_step 91 467 479 (by norm_num) pr91 (nextPrime_eq 467 479 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr93 : pr 93 = 487 := by
  have := pr_step 92 479 487 (by norm_num) pr92 (nextPrime_eq 479 487 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr94 : pr 94 = 491 := by
  have := pr_step 93 487 491 (by norm_num) pr93 (nextPrime_eq 487 491 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr95 : pr 95 = 499 := by
  have := pr_step 94 491 499 (by norm_num) pr94 (nextPrime_eq 491 499 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr96 : pr 96 = 503 := by
  have := pr_step 95 499 503 (by norm_num) pr95 (nextPrime_eq 499 503 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr97 : pr 97 = 509 := by
  have := pr_step 96 503 509 (by norm_num) pr96 (nextPrime_eq 503 509 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr98 : pr 98 = 521 := by
  have := pr_step 97 509 521 (by norm_num) pr97 (nextPrime_eq 509 521 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr99 : pr 99 = 523 := by
  have := pr_step 98 521 523 (by norm_num) pr98 (nextPrime_eq 521 523 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma pr100 : pr 100 = 541 := by
  have := pr_step 99 523 541 (by norm_num) pr99 (nextPrime_eq 523 541 (by norm_num) (by norm_num) (by norm_num) (by intro q h1 h2; interval_cases q <;> norm_num))
  simpa using this

open OMA.S_oeis_a337121 in
lemma case4 : 0 < a 4 := by
  unfold a
  rw [pr4]
  refine Finset.card_pos.2 ⟨(5, 3), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case5 : 0 < a 5 := by
  unfold a
  rw [pr5]
  refine Finset.card_pos.2 ⟨(7, 5), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case6 : 0 < a 6 := by
  unfold a
  rw [pr6]
  refine Finset.card_pos.2 ⟨(11, 3), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case7 : 0 < a 7 := by
  unfold a
  rw [pr7]
  refine Finset.card_pos.2 ⟨(11, 7), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case8 : 0 < a 8 := by
  unfold a
  rw [pr8]
  refine Finset.card_pos.2 ⟨(17, 5), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case9 : 0 < a 9 := by
  unfold a
  rw [pr9]
  refine Finset.card_pos.2 ⟨(13, 11), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case10 : 0 < a 10 := by
  unfold a
  rw [pr10]
  refine Finset.card_pos.2 ⟨(17, 13), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case11 : 0 < a 11 := by
  unfold a
  rw [pr11]
  refine Finset.card_pos.2 ⟨(23, 11), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case12 : 0 < a 12 := by
  unfold a
  rw [pr12]
  refine Finset.card_pos.2 ⟨(23, 17), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case13 : 0 < a 13 := by
  unfold a
  rw [pr13]
  refine Finset.card_pos.2 ⟨(23, 19), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case14 : 0 < a 14 := by
  unfold a
  rw [pr14]
  refine Finset.card_pos.2 ⟨(29, 17), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case15 : 0 < a 15 := by
  unfold a
  rw [pr15]
  refine Finset.card_pos.2 ⟨(31, 19), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case16 : 0 < a 16 := by
  unfold a
  rw [pr16]
  refine Finset.card_pos.2 ⟨(31, 23), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case17 : 0 < a 17 := by
  unfold a
  rw [pr17]
  refine Finset.card_pos.2 ⟨(31, 29), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case18 : 0 < a 18 := by
  unfold a
  rw [pr18]
  refine Finset.card_pos.2 ⟨(41, 23), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case19 : 0 < a 19 := by
  unfold a
  rw [pr19]
  refine Finset.card_pos.2 ⟨(41, 29), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case20 : 0 < a 20 := by
  unfold a
  rw [pr20]
  refine Finset.card_pos.2 ⟨(43, 31), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case21 : 0 < a 21 := by
  unfold a
  rw [pr21]
  refine Finset.card_pos.2 ⟨(47, 29), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case22 : 0 < a 22 := by
  unfold a
  rw [pr22]
  refine Finset.card_pos.2 ⟨(47, 37), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case23 : 0 < a 23 := by
  unfold a
  rw [pr23]
  refine Finset.card_pos.2 ⟨(43, 41), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case24 : 0 < a 24 := by
  unfold a
  rw [pr24]
  refine Finset.card_pos.2 ⟨(47, 43), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case25 : 0 < a 25 := by
  unfold a
  rw [pr25]
  refine Finset.card_pos.2 ⟨(53, 47), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case26 : 0 < a 26 := by
  unfold a
  rw [pr26]
  refine Finset.card_pos.2 ⟨(59, 43), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case27 : 0 < a 27 := by
  unfold a
  rw [pr27]
  refine Finset.card_pos.2 ⟨(59, 47), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case28 : 0 < a 28 := by
  unfold a
  rw [pr28]
  refine Finset.card_pos.2 ⟨(67, 43), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case29 : 0 < a 29 := by
  unfold a
  rw [pr29]
  refine Finset.card_pos.2 ⟨(59, 53), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case30 : 0 < a 30 := by
  unfold a
  rw [pr30]
  refine Finset.card_pos.2 ⟨(61, 53), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case31 : 0 < a 31 := by
  unfold a
  rw [pr31]
  refine Finset.card_pos.2 ⟨(71, 59), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case32 : 0 < a 32 := by
  unfold a
  rw [pr32]
  refine Finset.card_pos.2 ⟨(73, 61), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case33 : 0 < a 33 := by
  unfold a
  rw [pr33]
  refine Finset.card_pos.2 ⟨(71, 67), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case34 : 0 < a 34 := by
  unfold a
  rw [pr34]
  refine Finset.card_pos.2 ⟨(83, 59), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case35 : 0 < a 35 := by
  unfold a
  rw [pr35]
  refine Finset.card_pos.2 ⟨(79, 71), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case36 : 0 < a 36 := by
  unfold a
  rw [pr36]
  refine Finset.card_pos.2 ⟨(83, 71), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case37 : 0 < a 37 := by
  unfold a
  rw [pr37]
  refine Finset.card_pos.2 ⟨(89, 71), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case38 : 0 < a 38 := by
  unfold a
  rw [pr38]
  refine Finset.card_pos.2 ⟨(89, 79), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case39 : 0 < a 39 := by
  unfold a
  rw [pr39]
  refine Finset.card_pos.2 ⟨(97, 73), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case40 : 0 < a 40 := by
  unfold a
  rw [pr40]
  refine Finset.card_pos.2 ⟨(97, 79), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case41 : 0 < a 41 := by
  unfold a
  rw [pr41]
  refine Finset.card_pos.2 ⟨(103, 79), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case42 : 0 < a 42 := by
  unfold a
  rw [pr42]
  refine Finset.card_pos.2 ⟨(101, 83), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case43 : 0 < a 43 := by
  unfold a
  rw [pr43]
  refine Finset.card_pos.2 ⟨(113, 83), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case44 : 0 < a 44 := by
  unfold a
  rw [pr44]
  refine Finset.card_pos.2 ⟨(107, 89), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case45 : 0 < a 45 := by
  unfold a
  rw [pr45]
  refine Finset.card_pos.2 ⟨(101, 97), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case46 : 0 < a 46 := by
  unfold a
  rw [pr46]
  refine Finset.card_pos.2 ⟨(107, 97), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case47 : 0 < a 47 := by
  unfold a
  rw [pr47]
  refine Finset.card_pos.2 ⟨(113, 101), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case48 : 0 < a 48 := by
  unfold a
  rw [pr48]
  refine Finset.card_pos.2 ⟨(137, 89), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case49 : 0 < a 49 := by
  unfold a
  rw [pr49]
  refine Finset.card_pos.2 ⟨(127, 103), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case50 : 0 < a 50 := by
  unfold a
  rw [pr50]
  refine Finset.card_pos.2 ⟨(127, 107), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case51 : 0 < a 51 := by
  unfold a
  rw [pr51]
  refine Finset.card_pos.2 ⟨(127, 109), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case52 : 0 < a 52 := by
  unfold a
  rw [pr52]
  refine Finset.card_pos.2 ⟨(137, 107), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case53 : 0 < a 53 := by
  unfold a
  rw [pr53]
  refine Finset.card_pos.2 ⟨(131, 113), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case54 : 0 < a 54 := by
  unfold a
  rw [pr54]
  refine Finset.card_pos.2 ⟨(151, 103), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case55 : 0 < a 55 := by
  unfold a
  rw [pr55]
  refine Finset.card_pos.2 ⟨(131, 127), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case56 : 0 < a 56 := by
  unfold a
  rw [pr56]
  refine Finset.card_pos.2 ⟨(139, 127), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case57 : 0 < a 57 := by
  unfold a
  rw [pr57]
  refine Finset.card_pos.2 ⟨(139, 131), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case58 : 0 < a 58 := by
  unfold a
  rw [pr58]
  refine Finset.card_pos.2 ⟨(163, 113), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case59 : 0 < a 59 := by
  unfold a
  rw [pr59]
  refine Finset.card_pos.2 ⟨(149, 131), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case60 : 0 < a 60 := by
  unfold a
  rw [pr60]
  refine Finset.card_pos.2 ⟨(151, 137), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case61 : 0 < a 61 := by
  unfold a
  rw [pr61]
  refine Finset.card_pos.2 ⟨(149, 137), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case62 : 0 < a 62 := by
  unfold a
  rw [pr62]
  refine Finset.card_pos.2 ⟨(157, 139), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case63 : 0 < a 63 := by
  unfold a
  rw [pr63]
  refine Finset.card_pos.2 ⟨(173, 137), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case64 : 0 < a 64 := by
  unfold a
  rw [pr64]
  refine Finset.card_pos.2 ⟨(163, 151), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case65 : 0 < a 65 := by
  unfold a
  rw [pr65]
  refine Finset.card_pos.2 ⟨(167, 149), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case66 : 0 < a 66 := by
  unfold a
  rw [pr66]
  refine Finset.card_pos.2 ⟨(163, 157), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case67 : 0 < a 67 := by
  unfold a
  rw [pr67]
  refine Finset.card_pos.2 ⟨(173, 163), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case68 : 0 < a 68 := by
  unfold a
  rw [pr68]
  refine Finset.card_pos.2 ⟨(173, 167), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case69 : 0 < a 69 := by
  unfold a
  rw [pr69]
  refine Finset.card_pos.2 ⟨(191, 163), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case70 : 0 < a 70 := by
  unfold a
  rw [pr70]
  refine Finset.card_pos.2 ⟨(179, 173), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case71 : 0 < a 71 := by
  unfold a
  rw [pr71]
  refine Finset.card_pos.2 ⟨(181, 173), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case72 : 0 < a 72 := by
  unfold a
  rw [pr72]
  refine Finset.card_pos.2 ⟨(181, 179), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case73 : 0 < a 73 := by
  unfold a
  rw [pr73]
  refine Finset.card_pos.2 ⟨(191, 179), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case74 : 0 < a 74 := by
  unfold a
  rw [pr74]
  refine Finset.card_pos.2 ⟨(197, 179), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case75 : 0 < a 75 := by
  unfold a
  rw [pr75]
  refine Finset.card_pos.2 ⟨(239, 151), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case76 : 0 < a 76 := by
  unfold a
  rw [pr76]
  refine Finset.card_pos.2 ⟨(193, 191), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case77 : 0 < a 77 := by
  unfold a
  rw [pr77]
  refine Finset.card_pos.2 ⟨(197, 193), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case78 : 0 < a 78 := by
  unfold a
  rw [pr78]
  refine Finset.card_pos.2 ⟨(211, 191), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case79 : 0 < a 79 := by
  unfold a
  rw [pr79]
  refine Finset.card_pos.2 ⟨(211, 193), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case80 : 0 < a 80 := by
  unfold a
  rw [pr80]
  refine Finset.card_pos.2 ⟨(233, 179), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case81 : 0 < a 81 := by
  unfold a
  rw [pr81]
  refine Finset.card_pos.2 ⟨(223, 199), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case82 : 0 < a 82 := by
  unfold a
  rw [pr82]
  refine Finset.card_pos.2 ⟨(233, 193), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case83 : 0 < a 83 := by
  unfold a
  rw [pr83]
  refine Finset.card_pos.2 ⟨(223, 211), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case84 : 0 < a 84 := by
  unfold a
  rw [pr84]
  refine Finset.card_pos.2 ⟨(233, 211), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case85 : 0 < a 85 := by
  unfold a
  rw [pr85]
  refine Finset.card_pos.2 ⟨(269, 173), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case86 : 0 < a 86 := by
  unfold a
  rw [pr86]
  refine Finset.card_pos.2 ⟨(239, 211), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case87 : 0 < a 87 := by
  unfold a
  rw [pr87]
  refine Finset.card_pos.2 ⟨(227, 223), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case88 : 0 < a 88 := by
  unfold a
  rw [pr88]
  refine Finset.card_pos.2 ⟨(233, 227), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case89 : 0 < a 89 := by
  unfold a
  rw [pr89]
  refine Finset.card_pos.2 ⟨(233, 229), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case90 : 0 < a 90 := by
  unfold a
  rw [pr90]
  refine Finset.card_pos.2 ⟨(239, 227), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case91 : 0 < a 91 := by
  unfold a
  rw [pr91]
  refine Finset.card_pos.2 ⟨(241, 229), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case92 : 0 < a 92 := by
  unfold a
  rw [pr92]
  refine Finset.card_pos.2 ⟨(241, 239), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case93 : 0 < a 93 := by
  unfold a
  rw [pr93]
  refine Finset.card_pos.2 ⟨(251, 239), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case94 : 0 < a 94 := by
  unfold a
  rw [pr94]
  refine Finset.card_pos.2 ⟨(263, 233), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case95 : 0 < a 95 := by
  unfold a
  rw [pr95]
  refine Finset.card_pos.2 ⟨(263, 239), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case96 : 0 < a 96 := by
  unfold a
  rw [pr96]
  refine Finset.card_pos.2 ⟨(269, 239), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case97 : 0 < a 97 := by
  unfold a
  rw [pr97]
  refine Finset.card_pos.2 ⟨(271, 239), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case98 : 0 < a 98 := by
  unfold a
  rw [pr98]
  refine Finset.card_pos.2 ⟨(271, 257), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case99 : 0 < a 99 := by
  unfold a
  rw [pr99]
  refine Finset.card_pos.2 ⟨(269, 257), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

open OMA.S_oeis_a337121 in
lemma case100 : 0 < a 100 := by
  unfold a
  rw [pr100]
  refine Finset.card_pos.2 ⟨(281, 263), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n h4 h100
  interval_cases n
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99
  · exact case100
