import OMAReductions.R_oeis_a324245_R1

-- Vaillant and Delarue's modified Collatz map. Reduction by @flcl42.
-- @faddat proved the residue split in PR #181960. LocalSymmetry uses shared
-- affine transitions for the 52 nonexceptional residues. OpenAI Codex, gpt-6.2-astra.
open OMA.S_oeis_a324245

private theorem transport (u v q : ℕ) (hu : 4 ∣ u) :
    a (u*q+v) = (if v%2=1 then 3*u/2 else if v%4=0 then 3*u/4 else u/4)*q + a v := by
  obtain ⟨k, rfl⟩ := hu
  have eqn : 4*k*q = 4*(k*q) := by rw [Nat.mul_assoc]
  have e2 : 3*(4*k)/2 = 6*k := by omega
  have e4 : 3*(4*k)/4 = 3*k := by omega
  have e1 : 4*k/4 = k := by omega
  simp only [eqn,e2,e4,e1,a]
  repeat' split
  all_goals simp only [Nat.mul_assoc] at * <;> omega

theorem OMA.solution : OMA.R_oeis_a324245_R1.H2 := by
  intro n hn he
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r, r<64 ∧ n=64*q+r :=
    ⟨n/64,n%64,Nat.mod_lt _ (by decide),(Nat.div_add_mod n 64).symm⟩
  rw [show (64*q+r)%64=r by omega] at he
  interval_cases r
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+0)) < _
    rw [(show a (64*q+0) = 48*q+0 from transport 64 0 q (by decide))]
    change 48*q+0 < 64*q+0
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+1))) < _
    rw [(show a (64*q+1) = 96*q+2 from transport 64 1 q (by decide)), (show a (96*q+2) = 24*q+0 from transport 96 2 q (by decide))]
    change 24*q+0 < 64*q+1
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+2)) < _
    rw [(show a (64*q+2) = 16*q+0 from transport 64 2 q (by decide))]
    change 16*q+0 < 64*q+2
    omega
  · refine ⟨4, by decide, ?_⟩
    change a (a (a (a ((64*q+3))))) < _
    rw [(show a (64*q+3) = 96*q+5 from transport 64 3 q (by decide)), (show a (96*q+5) = 144*q+8 from transport 96 5 q (by decide)), (show a (144*q+8) = 108*q+6 from transport 144 8 q (by decide)), (show a (108*q+6) = 27*q+1 from transport 108 6 q (by decide))]
    change 27*q+1 < 64*q+3
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+4)) < _
    rw [(show a (64*q+4) = 48*q+3 from transport 64 4 q (by decide))]
    change 48*q+3 < 64*q+4
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+5)))) < _
    rw [(show a (64*q+5) = 96*q+8 from transport 64 5 q (by decide)), (show a (96*q+8) = 72*q+6 from transport 96 8 q (by decide)), (show a (72*q+6) = 18*q+1 from transport 72 6 q (by decide))]
    change 18*q+1 < 64*q+5
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+6)) < _
    rw [(show a (64*q+6) = 16*q+1 from transport 64 6 q (by decide))]
    change 16*q+1 < 64*q+6
    omega
  · refine ⟨4, by decide, ?_⟩
    change a (a (a (a ((64*q+7))))) < _
    rw [(show a (64*q+7) = 96*q+11 from transport 64 7 q (by decide)), (show a (96*q+11) = 144*q+17 from transport 96 11 q (by decide)), (show a (144*q+17) = 216*q+26 from transport 144 17 q (by decide)), (show a (216*q+26) = 54*q+6 from transport 216 26 q (by decide))]
    change 54*q+6 < 64*q+7
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+8)) < _
    rw [(show a (64*q+8) = 48*q+6 from transport 64 8 q (by decide))]
    change 48*q+6 < 64*q+8
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+9))) < _
    rw [(show a (64*q+9) = 96*q+14 from transport 64 9 q (by decide)), (show a (96*q+14) = 24*q+3 from transport 96 14 q (by decide))]
    change 24*q+3 < 64*q+9
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+10)) < _
    rw [(show a (64*q+10) = 16*q+2 from transport 64 10 q (by decide))]
    change 16*q+2 < 64*q+10
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+11)))) < _
    rw [(show a (64*q+11) = 96*q+17 from transport 64 11 q (by decide)), (show a (96*q+17) = 144*q+26 from transport 96 17 q (by decide)), (show a (144*q+26) = 36*q+6 from transport 144 26 q (by decide))]
    change 36*q+6 < 64*q+11
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+12)) < _
    rw [(show a (64*q+12) = 48*q+9 from transport 64 12 q (by decide))]
    change 48*q+9 < 64*q+12
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+14)) < _
    rw [(show a (64*q+14) = 16*q+3 from transport 64 14 q (by decide))]
    change 16*q+3 < 64*q+14
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+16)) < _
    rw [(show a (64*q+16) = 48*q+12 from transport 64 16 q (by decide))]
    change 48*q+12 < 64*q+16
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+17))) < _
    rw [(show a (64*q+17) = 96*q+26 from transport 64 17 q (by decide)), (show a (96*q+26) = 24*q+6 from transport 96 26 q (by decide))]
    change 24*q+6 < 64*q+17
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+18)) < _
    rw [(show a (64*q+18) = 16*q+4 from transport 64 18 q (by decide))]
    change 16*q+4 < 64*q+18
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+20)) < _
    rw [(show a (64*q+20) = 48*q+15 from transport 64 20 q (by decide))]
    change 48*q+15 < 64*q+20
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+21)))) < _
    rw [(show a (64*q+21) = 96*q+32 from transport 64 21 q (by decide)), (show a (96*q+32) = 72*q+24 from transport 96 32 q (by decide)), (show a (72*q+24) = 54*q+18 from transport 72 24 q (by decide))]
    change 54*q+18 < 64*q+21
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+22)) < _
    rw [(show a (64*q+22) = 16*q+5 from transport 64 22 q (by decide))]
    change 16*q+5 < 64*q+22
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+24)) < _
    rw [(show a (64*q+24) = 48*q+18 from transport 64 24 q (by decide))]
    change 48*q+18 < 64*q+24
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+25))) < _
    rw [(show a (64*q+25) = 96*q+38 from transport 64 25 q (by decide)), (show a (96*q+38) = 24*q+9 from transport 96 38 q (by decide))]
    change 24*q+9 < 64*q+25
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+26)) < _
    rw [(show a (64*q+26) = 16*q+6 from transport 64 26 q (by decide))]
    change 16*q+6 < 64*q+26
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+27)))) < _
    rw [(show a (64*q+27) = 96*q+41 from transport 64 27 q (by decide)), (show a (96*q+41) = 144*q+62 from transport 96 41 q (by decide)), (show a (144*q+62) = 36*q+15 from transport 144 62 q (by decide))]
    change 36*q+15 < 64*q+27
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+28)) < _
    rw [(show a (64*q+28) = 48*q+21 from transport 64 28 q (by decide))]
    change 48*q+21 < 64*q+28
    omega
  · refine ⟨4, by decide, ?_⟩
    change a (a (a (a ((64*q+29))))) < _
    rw [(show a (64*q+29) = 96*q+44 from transport 64 29 q (by decide)), (show a (96*q+44) = 72*q+33 from transport 96 44 q (by decide)), (show a (72*q+33) = 108*q+50 from transport 72 33 q (by decide)), (show a (108*q+50) = 27*q+12 from transport 108 50 q (by decide))]
    change 27*q+12 < 64*q+29
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+30)) < _
    rw [(show a (64*q+30) = 16*q+7 from transport 64 30 q (by decide))]
    change 16*q+7 < 64*q+30
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+32)) < _
    rw [(show a (64*q+32) = 48*q+24 from transport 64 32 q (by decide))]
    change 48*q+24 < 64*q+32
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+33))) < _
    rw [(show a (64*q+33) = 96*q+50 from transport 64 33 q (by decide)), (show a (96*q+50) = 24*q+12 from transport 96 50 q (by decide))]
    change 24*q+12 < 64*q+33
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+34)) < _
    rw [(show a (64*q+34) = 16*q+8 from transport 64 34 q (by decide))]
    change 16*q+8 < 64*q+34
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+36)) < _
    rw [(show a (64*q+36) = 48*q+27 from transport 64 36 q (by decide))]
    change 48*q+27 < 64*q+36
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+37)))) < _
    rw [(show a (64*q+37) = 96*q+56 from transport 64 37 q (by decide)), (show a (96*q+56) = 72*q+42 from transport 96 56 q (by decide)), (show a (72*q+42) = 18*q+10 from transport 72 42 q (by decide))]
    change 18*q+10 < 64*q+37
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+38)) < _
    rw [(show a (64*q+38) = 16*q+9 from transport 64 38 q (by decide))]
    change 16*q+9 < 64*q+38
    omega
  · refine ⟨4, by decide, ?_⟩
    change a (a (a (a ((64*q+39))))) < _
    rw [(show a (64*q+39) = 96*q+59 from transport 64 39 q (by decide)), (show a (96*q+59) = 144*q+89 from transport 96 59 q (by decide)), (show a (144*q+89) = 216*q+134 from transport 144 89 q (by decide)), (show a (216*q+134) = 54*q+33 from transport 216 134 q (by decide))]
    change 54*q+33 < 64*q+39
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+40)) < _
    rw [(show a (64*q+40) = 48*q+30 from transport 64 40 q (by decide))]
    change 48*q+30 < 64*q+40
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+41))) < _
    rw [(show a (64*q+41) = 96*q+62 from transport 64 41 q (by decide)), (show a (96*q+62) = 24*q+15 from transport 96 62 q (by decide))]
    change 24*q+15 < 64*q+41
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+42)) < _
    rw [(show a (64*q+42) = 16*q+10 from transport 64 42 q (by decide))]
    change 16*q+10 < 64*q+42
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+43)))) < _
    rw [(show a (64*q+43) = 96*q+65 from transport 64 43 q (by decide)), (show a (96*q+65) = 144*q+98 from transport 96 65 q (by decide)), (show a (144*q+98) = 36*q+24 from transport 144 98 q (by decide))]
    change 36*q+24 < 64*q+43
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+44)) < _
    rw [(show a (64*q+44) = 48*q+33 from transport 64 44 q (by decide))]
    change 48*q+33 < 64*q+44
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+46)) < _
    rw [(show a (64*q+46) = 16*q+11 from transport 64 46 q (by decide))]
    change 16*q+11 < 64*q+46
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+48)) < _
    rw [(show a (64*q+48) = 48*q+36 from transport 64 48 q (by decide))]
    change 48*q+36 < 64*q+48
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+49))) < _
    rw [(show a (64*q+49) = 96*q+74 from transport 64 49 q (by decide)), (show a (96*q+74) = 24*q+18 from transport 96 74 q (by decide))]
    change 24*q+18 < 64*q+49
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+50)) < _
    rw [(show a (64*q+50) = 16*q+12 from transport 64 50 q (by decide))]
    change 16*q+12 < 64*q+50
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+52)) < _
    rw [(show a (64*q+52) = 48*q+39 from transport 64 52 q (by decide))]
    change 48*q+39 < 64*q+52
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+53)))) < _
    rw [(show a (64*q+53) = 96*q+80 from transport 64 53 q (by decide)), (show a (96*q+80) = 72*q+60 from transport 96 80 q (by decide)), (show a (72*q+60) = 54*q+45 from transport 72 60 q (by decide))]
    change 54*q+45 < 64*q+53
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+54)) < _
    rw [(show a (64*q+54) = 16*q+13 from transport 64 54 q (by decide))]
    change 16*q+13 < 64*q+54
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+56)) < _
    rw [(show a (64*q+56) = 48*q+42 from transport 64 56 q (by decide))]
    change 48*q+42 < 64*q+56
    omega
  · refine ⟨2, by decide, ?_⟩
    change a (a ((64*q+57))) < _
    rw [(show a (64*q+57) = 96*q+86 from transport 64 57 q (by decide)), (show a (96*q+86) = 24*q+21 from transport 96 86 q (by decide))]
    change 24*q+21 < 64*q+57
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+58)) < _
    rw [(show a (64*q+58) = 16*q+14 from transport 64 58 q (by decide))]
    change 16*q+14 < 64*q+58
    omega
  · refine ⟨3, by decide, ?_⟩
    change a (a (a ((64*q+59)))) < _
    rw [(show a (64*q+59) = 96*q+89 from transport 64 59 q (by decide)), (show a (96*q+89) = 144*q+134 from transport 96 89 q (by decide)), (show a (144*q+134) = 36*q+33 from transport 144 134 q (by decide))]
    change 36*q+33 < 64*q+59
    omega
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+60)) < _
    rw [(show a (64*q+60) = 48*q+45 from transport 64 60 q (by decide))]
    change 48*q+45 < 64*q+60
    omega
  · exact (he (by decide)).elim
  · refine ⟨1, by decide, ?_⟩
    change a ((64*q+62)) < _
    rw [(show a (64*q+62) = 16*q+15 from transport 64 62 q (by decide))]
    change 16*q+15 < 64*q+62
    omega
  · exact (he (by decide)).elim
