import OMAReductions.R_oeis_a350034_R1_H2_R1_H1_R1

/-!
Lift the 83 unresolved residue classes modulo 6912 to modulus 497664.
Affine iteration certificates establish strict descent on 3812 of the
5976 lifts. The remaining classes are 5 or 29 modulo 48.
Each table entry pairs a base residue with a mask; bit j denotes the lift
obtained by adding 6912 * j. The two hypotheses use disjoint base residues.


Credit: @k-karthik-pai
The affine iteration engine is adapted from @TheBeems's merged reduction
https://github.com/lefttosolve2/open-math-agents/pull/243946 (Apache-2.0).
-/

namespace OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a350034 Function

/-- Strict descent for the unresolved classes in the residue 5 modulo 48. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → (([(149, 3256645267167915311880), (1013, 4351984797938692647915), (1301, 2324280743854094548959),
      (1589, 749446310461019037864), (1877, 4593076575141652725180), (2165, 2935317813327529197495),
      (2453, 3863165896625909605680), (2885, 187361577615254759466), (3029, 1204825843600485077073),
      (3317, 2314597300425121954173), (3605, 2206646697121465892475), (3893, 18451248773117050896),
      (4469, 4537311311351030085591), (4757, 4699234586429818322682), (5333, 2306406096639631362),
      (5621, 3222320658899287322286), (5909, 299831666663245234436), (6341, 641171887666562646060),
      (6485, 320585926241095278870), (6773, 3581848102932370820130)] : List (ℕ × ℕ)).any fun p =>
      p.1 == (n % 497664) % 6912 && p.2.testBit ((n % 497664) / 6912)) = true →
    ∃ k : ℕ, (a^[k]) n < n

/-- Strict descent for the unresolved classes in the residue 29 modulo 48. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → (([(221, 4121601997925050449086), (317, 151071851679464861835), (365, 419890068709165912845),
      (509, 332691180789250934820), (749, 4666916826838196532217), (797, 4722365356694860447738),
      (1037, 1423178940042906776730), (1085, 2398662340505216614432), (1517, 2249781773855937783735),
      (1661, 3581848105131394075650), (1901, 299832792288274170116), (1949, 3990019287609690964384),
      (2045, 2948871344308816370655), (2237, 2848668217898595215540), (2477, 4343973724894645710326),
      (2525, 25442541154044305670), (2765, 2661529446314007478560), (2957, 895462166985842920200),
      (3101, 600818506699647255049), (3245, 36902497546234101792), (3341, 2398662340505208227872),
      (3389, 4571909663428878262269), (3677, 4537574218907224891375), (3773, 1769137635243350259615),
      (3821, 74958198140787757121), (3965, 1802072725675481794243), (4205, 3730971320321750732164),
      (4253, 4721790022117333401599), (4493, 3899807824622325025190), (4541, 241447868539119350355),
      (4973, 2441329727393142937605), (5117, 1481594575197240840513), (5357, 599665866670000345609),
      (5405, 2948013518522867941181), (5501, 36902497546234101792), (5693, 3040427735546209932105),
      (5933, 3391890551939239182175), (5981, 4555138469453811149820), (6221, 231071641517960214043),
      (6413, 1550990264516721513552), (6557, 149916396281542484098), (6701, 4113407437331448659190),
      (6797, 1995874616477009391825), (6845, 3522967477143606328062)] : List (ℕ × ℕ)).any fun p =>
      p.1 == (n % 497664) % 6912 && p.2.testBit ((n % 497664) / 6912)) = true →
    ∃ k : ℕ, (a^[k]) n < n

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1_H1_R1.H1 := by
  intro low high n hn hres
  let bases : List ℕ := [149, 173, 221, 317, 365, 509, 605, 749, 797, 1013, 1037, 1085,
      1301, 1373, 1469, 1517, 1589, 1613, 1661, 1877, 1901, 1949, 2045, 2093,
      2165, 2237, 2333, 2453, 2477, 2525, 2765, 2813, 2885, 2957, 3029, 3101,
      3197, 3245, 3317, 3341, 3389, 3605, 3629, 3677, 3773, 3821, 3893, 3965,
      4061, 4205, 4253, 4469, 4493, 4541, 4757, 4829, 4925, 4973, 5069, 5117,
      5333, 5357, 5405, 5501, 5549, 5621, 5693, 5789, 5909, 5933, 5981, 6197,
      6221, 6269, 6341, 6413, 6485, 6557, 6653, 6701, 6773, 6797, 6845]
  change n % 6912 ∈ bases at hres
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  have advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
      a (evalAffine p u) = evalAffine q u := by
    rcases p with ⟨c, b⟩
    have hc : c % 6 = 0 := by
      by_contra hc
      simp [advance, hc] at h
    have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have hg : (c*u+b).gcd 6 = b.gcd 6 := by
      obtain ⟨j, hj⟩ := hd6
      rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
    simp only [advance, if_pos hc] at h
    by_cases hd : 1 < b.gcd 6
    · rw [if_pos hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = c / b.gcd 6 * u + b / b.gcd 6
      rw [hg, if_pos hd]
      let d := b.gcd 6
      have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
      have hdb : d ∣ b := Nat.gcd_dvd_left b 6
      have hdcb : d ∣ c*u+b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
      change (c*u+b) / d = c / d * u + b / d
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
      calc
        d * ((c*u+b) / d) = c*u+b := Nat.mul_div_cancel' hdcb
        _ = d * (c / d * u + b / d) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
    · rw [if_neg hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = 5*c*u+(5*b+1)
      rw [hg, if_neg hd]
      ring

  let lower (r : ℕ) (q : ℕ × ℕ) : Bool :=
    decide (q.1 ≤ 497664) && decide (q.2 < r)
  let search (r fuel : ℕ) : (ℕ × ℕ) → Option (ℕ × (ℕ × ℕ)) :=
    Nat.rec (fun _ => none)
      (fun _ previous p =>
        match advance p with
        | none => none
        | some q =>
            if lower r q = true then some (1, q)
            else (previous q).map (fun w => (w.1 + 1, w.2))) fuel
  have search_sound {r fuel : ℕ} {p q : ℕ × ℕ} {i : ℕ}
      (h : search r fuel p = some (i, q)) (u : ℕ) :
      (a^[i]) (evalAffine p u) = evalAffine q u ∧ lower r q = true := by
    induction fuel generalizing p q i with
    | zero => simp [search] at h
    | succ f ih =>
      cases hstep : advance p with
      | none => simp [search, hstep] at h
      | some v =>
        have he := advance_sound hstep u
        by_cases hv : lower r v = true
        · simp only [search, hstep, if_pos hv] at h
          cases h
          exact ⟨by simpa only [Function.iterate_one] using he, hv⟩
        · cases hw : search r f v with
          | none => simp [search, hstep, hv, hw] at h
          | some w =>
            rcases w with ⟨j, w⟩
            simp only [search, hstep, if_neg hv, hw, Option.map_some] at h
            cases h
            have out := ih hw
            exact ⟨by rw [Function.iterate_succ_apply, he, out.1], out.2⟩

  let cert (r : ℕ) := search r 24 (497664, r)
  let unresolved (r : ℕ) : Bool :=
    decide ((([(149, 3256645267167915311880), (1013, 4351984797938692647915), (1301, 2324280743854094548959),
      (1589, 749446310461019037864), (1877, 4593076575141652725180), (2165, 2935317813327529197495),
      (2453, 3863165896625909605680), (2885, 187361577615254759466), (3029, 1204825843600485077073),
      (3317, 2314597300425121954173), (3605, 2206646697121465892475), (3893, 18451248773117050896),
      (4469, 4537311311351030085591), (4757, 4699234586429818322682), (5333, 2306406096639631362),
      (5621, 3222320658899287322286), (5909, 299831666663245234436), (6341, 641171887666562646060),
      (6485, 320585926241095278870), (6773, 3581848102932370820130)] : List (ℕ × ℕ)).any fun p =>
      p.1 == r % 6912 && p.2.testBit (r / 6912)) = true ∨ (([(221, 4121601997925050449086), (317, 151071851679464861835), (365, 419890068709165912845),
      (509, 332691180789250934820), (749, 4666916826838196532217), (797, 4722365356694860447738),
      (1037, 1423178940042906776730), (1085, 2398662340505216614432), (1517, 2249781773855937783735),
      (1661, 3581848105131394075650), (1901, 299832792288274170116), (1949, 3990019287609690964384),
      (2045, 2948871344308816370655), (2237, 2848668217898595215540), (2477, 4343973724894645710326),
      (2525, 25442541154044305670), (2765, 2661529446314007478560), (2957, 895462166985842920200),
      (3101, 600818506699647255049), (3245, 36902497546234101792), (3341, 2398662340505208227872),
      (3389, 4571909663428878262269), (3677, 4537574218907224891375), (3773, 1769137635243350259615),
      (3821, 74958198140787757121), (3965, 1802072725675481794243), (4205, 3730971320321750732164),
      (4253, 4721790022117333401599), (4493, 3899807824622325025190), (4541, 241447868539119350355),
      (4973, 2441329727393142937605), (5117, 1481594575197240840513), (5357, 599665866670000345609),
      (5405, 2948013518522867941181), (5501, 36902497546234101792), (5693, 3040427735546209932105),
      (5933, 3391890551939239182175), (5981, 4555138469453811149820), (6221, 231071641517960214043),
      (6413, 1550990264516721513552), (6557, 149916396281542484098), (6701, 4113407437331448659190),
      (6797, 1995874616477009391825), (6845, 3522967477143606328062)] : List (ℕ × ℕ)).any fun p =>
      p.1 == r % 6912 && p.2.testBit (r / 6912)) = true)
  have checked : (List.range 72).all (fun j => bases.all (fun b =>
      let r := b + 6912 * j
      (cert r).isSome || unresolved r)) = true := by
    decide +kernel
  let r := n % 497664
  let u := n / 497664
  let b := r % 6912
  let j := r / 6912
  have hr_lt : r < 497664 := Nat.mod_lt _ (by decide)
  have hj : j ∈ List.range 72 := by
    apply List.mem_range.mpr
    change r / 6912 < 72
    omega
  have hb : b ∈ bases := by
    dsimp [b, r]
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 6912 ∣ 497664)] using hres
  have hr : b + 6912 * j = r := Nat.mod_add_div _ _
  have covered := List.all_eq_true.mp (List.all_eq_true.mp checked j hj) b hb
  change ((cert (b + 6912 * j)).isSome || unresolved (b + 6912 * j)) = true at covered
  rw [hr] at covered
  cases hc : cert r with
  | none =>
    have hm : unresolved r = true := by simpa only [hc, Option.isSome_none, Bool.false_or] using covered
    simp only [unresolved, decide_eq_true_eq] at hm
    exact hm.elim (low n hn) (high n hn)
  | some witness =>
    obtain ⟨i, q⟩ := witness
    have ⟨hit, test⟩ := search_sound (r := r) (fuel := 24)
      (p := (497664, r)) (q := q) (i := i) hc u
    change (a^[i]) (497664 * u + r) = q.1 * u + q.2 at hit
    have he : 497664 * u + r = n := by
      simpa [Nat.add_comm] using Nat.mod_add_div n 497664
    rw [he] at hit
    have bounds : q.1 ≤ 497664 ∧ q.2 < r := by
      simpa [lower, Bool.and_eq_true] using test
    refine ⟨i, ?_⟩
    rw [hit, ← he]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u bounds.1) bounds.2

end OMA.R_oeis_a350034_R1_H2_R1_H1_R1_H1_R1
