import OMAReductions.R_oeis_a236074_R1

namespace A236074Finite

open OMA.S_oeis_a236074

private def blocks : List ℕ := [
  0x02c01c03801a00b01303401301502a02101703402801102400d01601901901102001b01c03401a02e03000b023013027,
  0x02001202002103600601500400301000901100701800d00200100602600400301000f02802c01602e03601101b048017,
  0x02c01600905f00700d03201309f01403b02100b01000f00c03000a03000802601000502102804902201e02003000b019,
  0x00100603c00400301103000d01c01901a01103d00c02400a09800805d01200501c01c00d01a01203201300900e00701b,
  0x03000701e00d0180ea03001101407301c08801000f02201e01000f0b60430220180200be01c00d01a01802001000f002,
  0x00c03b00a05900803b00a0050080aa08e00502400a03c0080280e400504301601101200c02000a00e00802a03d005009,
  0x01206e01a04300e00b01801501800901400700200101000a01000800606800400300400300c05e00a068008052018005,
  0x00807b01400508603501000f01607a01a08401705d03901508605702a00b08e0cc08600d02408201603b00604d004003,
  0x02f00d01e04d01603203104401808802b02c00c03500a00b00800f01400506902e00c00f00a05500804c00c00500a00d,
  0x00f02f01b00d01201601b05c00e03e01e01c02500901300701204d01c05d00e04215002801000900d0070a4022045020,
  0x00c06900a00f00800602a0050030b401502c00c03b00a09c00801200c00500a00e00801800c00500a01500802a019005,
  0x07a01203901809a00e01301401e04400901000200101803107604101403600602a0040030080680180050a405d01405c,
  0x09a0a507001202701e00b00e02302f05601800905100701400c04a00a01000802a05e00503507e09002403f01e01b057,
  0x02101201302b02100e00c03d00a01000807c00c00500a05100805a05800509803105e03405206906801605e03e02d04b,
  0x0a00490a202206204e08400c0ae02601f04804c04600c02600a05a00802c01b00508c0540d203f01b01e01302f021034,
  0x0d205100f01c01501a04405104003401503e00d01f05e05b02d01600d0cc09602f02703305603602303e0a20280b4036,
  0x08001406601806601000f01406005106001000f01a01302a0d206400c00c00a01f00804605000500d01d01701c06201a,
  0x02900400302608202301d03000501203700c0be00a01b00804a01200506300700e01301e01702000902600701803a035,
  0x04801904007e01b02f05e0d207203109c02601301705c02b03804405e03603403101b03e02506906801707a03c013006,
  0x08a00e06007805601b00906300703606202b07001302c02b03a03405004a05402f02e0310a202104e03607e02b04401e,
  0x05605500902600703506202e0220370200170800520b403207a01f0560550d202f05e02904201102601f06601201702e,
  0x01a03900d01508c01505e0250580250de00d05e00d03c0310d206e03e03602e02503903206201203003503e00e03e042,
  0x02601904c02404a03101602c02602a05601b01603f02a01202a00b06a00e02403902400b00902f00701301c02801a03b,
  0x01201706c00900e00700502903200901e00701e02802c00e01801201801000901b00701e01000f01000f00701306202b,
  0x02a05104401605603202402903601f02602c00c01f00a01d00801804000505601502103302603701203907200d00e033,
  0x06603f06e03f07401f06001f01903903e02206601d05e02408603906003500200103e01c03a01a006025004003004003,
  0x01200a06e01b00e02502403a03e00901800703401f01403201a01201000f04c00e04c06304a02700902700700d03e01f,
  0x01906303e00907200704e05d04e01d06c01902601204603d04600e06a00c
]

private def witness (n : ℕ) : ℕ :=
  (blocks.getD ((n - 117) / 32) 0 /
    4096 ^ ((n - 117) % 32)) % 4096

private def indexValue (n k : ℕ) : ℕ :=
  Nat.totient k + Nat.totient (n - k) / 6 + 1

private def goodIndices : List ℕ :=
  [29, 79, 101, 103, 109]

private def certOK (n : ℕ) : Prop :=
  let k := witness n
  0 < k ∧ k < n ∧
  Nat.totient (n - k) % 6 = 0 ∧
  indexValue n k ∈ goodIndices

private theorem nth_cert (i q : ℕ)
    (hq : Nat.Prime q)
    (hc : Nat.count Nat.Prime q = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← hc]
  exact Nat.nth_count hq

private def primeCondition (p : ℕ) : Prop :=
  Nat.Prime p ∧
  Nat.Prime
    (Nat.nth Nat.Prime (2 * p - 1) -
      2 * Nat.nth Nat.Prime (p - 1)) ∧
  Nat.Prime
    (Nat.nth Nat.Prime (p - 1) -
      2 * Nat.nth Nat.Prime ((p - 1) / 2 - 1))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem good29 : primeCondition 29 := by
  have h1 : Nat.nth Nat.Prime 28 = 109 :=
    nth_cert 28 109 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 57 = 271 :=
    nth_cert 57 271 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 13 = 43 :=
    nth_cert 13 43 (by decide) (by decide +kernel)
  change Nat.Prime 29 ∧
    Nat.Prime (Nat.nth Nat.Prime 57 -
      2 * Nat.nth Nat.Prime 28) ∧
    Nat.Prime (Nat.nth Nat.Prime 28 -
      2 * Nat.nth Nat.Prime 13)
  rw [h1, h2, h3]
  decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem good79 : primeCondition 79 := by
  have h1 : Nat.nth Nat.Prime 78 = 401 :=
    nth_cert 78 401 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 157 = 929 :=
    nth_cert 157 929 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 38 = 167 :=
    nth_cert 38 167 (by decide) (by decide +kernel)
  change Nat.Prime 79 ∧
    Nat.Prime (Nat.nth Nat.Prime 157 -
      2 * Nat.nth Nat.Prime 78) ∧
    Nat.Prime (Nat.nth Nat.Prime 78 -
      2 * Nat.nth Nat.Prime 38)
  rw [h1, h2, h3]
  decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem good101 : primeCondition 101 := by
  have h1 : Nat.nth Nat.Prime 100 = 547 :=
    nth_cert 100 547 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 201 = 1231 :=
    nth_cert 201 1231 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 49 = 229 :=
    nth_cert 49 229 (by decide) (by decide +kernel)
  change Nat.Prime 101 ∧
    Nat.Prime (Nat.nth Nat.Prime 201 -
      2 * Nat.nth Nat.Prime 100) ∧
    Nat.Prime (Nat.nth Nat.Prime 100 -
      2 * Nat.nth Nat.Prime 49)
  rw [h1, h2, h3]
  decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem good103 : primeCondition 103 := by
  have h1 : Nat.nth Nat.Prime 102 = 563 :=
    nth_cert 102 563 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 205 = 1277 :=
    nth_cert 205 1277 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 50 = 233 :=
    nth_cert 50 233 (by decide) (by decide +kernel)
  change Nat.Prime 103 ∧
    Nat.Prime (Nat.nth Nat.Prime 205 -
      2 * Nat.nth Nat.Prime 102) ∧
    Nat.Prime (Nat.nth Nat.Prime 102 -
      2 * Nat.nth Nat.Prime 50)
  rw [h1, h2, h3]
  decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem good109 : primeCondition 109 := by
  have h1 : Nat.nth Nat.Prime 108 = 599 :=
    nth_cert 108 599 (by decide) (by decide +kernel)
  have h2 : Nat.nth Nat.Prime 217 = 1361 :=
    nth_cert 217 1361 (by decide) (by decide +kernel)
  have h3 : Nat.nth Nat.Prime 53 = 251 :=
    nth_cert 53 251 (by decide) (by decide +kernel)
  change Nat.Prime 109 ∧
    Nat.Prime (Nat.nth Nat.Prime 217 -
      2 * Nat.nth Nat.Prime 108) ∧
    Nat.Prime (Nat.nth Nat.Prime 108 -
      2 * Nat.nth Nat.Prime 53)
  rw [h1, h2, h3]
  decide

private theorem good_of_mem (p : ℕ)
    (hp : p ∈ goodIndices) :
    primeCondition p := by
  simp only [goodIndices, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact good29
  · exact good79
  · exact good101
  · exact good103
  · exact good109

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem checkedBlock (b : ℕ) (hb : b < 28) :
    ∀ i : Fin 32,
      117 + 32 * b + i.val ≤ 1000 →
      certOK (117 + 32 * b + i.val) := by
  unfold certOK
  interval_cases b <;> decide +kernel

private theorem checked (n : ℕ)
    (hn : 116 < n) (hN : n ≤ 1000) :
    certOK n := by
  let b := (n - 117) / 32
  let i : Fin 32 :=
    ⟨(n - 117) % 32, Nat.mod_lt _ (by decide)⟩
  have hb : b < 28 := by
    dsimp [b]
    omega
  have he : 117 + 32 * b + i.val = n := by
    dsimp [b, i]
    omega
  have h := checkedBlock b hb i (by omega)
  rw [he] at h
  exact h

private theorem finite_predicate (n : ℕ) :
    ({t : ℕ | P n t} : Set ℕ).Finite := by
  refine (Set.finite_Iio n).subset ?_
  intro t ht
  change P n t at ht
  change t < n
  unfold P at ht
  try dsimp only at ht
  first
  | exact ht.2.1
  | exact ht.1.2
  | exact ht.1
  | exact ht.2.2.1
  | tauto
  | aesop
  | omega

set_option maxHeartbeats 5000000 in
private theorem predicate_of_certificate (n k p : ℕ)
    (hk0 : 0 < k)
    (hkn : k < n)
    (hd : Nat.totient (n - k) % 6 = 0)
    (hindex : p = indexValue n k)
    (hgp : primeCondition p) :
    P n k := by
  have hdvd : 6 ∣ Nat.totient (n - k) :=
    Nat.dvd_iff_mod_eq_zero.mpr hd

  have hi :
      p = Nat.totient k +
        Nat.totient (n - k) / 6 + 1 := by
    exact hindex

  have heq :
      6 * p =
        6 * Nat.totient k +
          Nat.totient (n - k) + 6 := by
    omega

  have heq' :
      p = (6 * Nat.totient k +
        Nat.totient (n - k) + 6) / 6 := by
    omega

  have heq'' :
      p = (6 * Nat.totient k +
        Nat.totient (n - k)) / 6 + 1 := by
    omega

  have hsumdvd :
      6 ∣ 6 * Nat.totient k +
        Nat.totient (n - k) + 6 := by
    exact ⟨p, by omega⟩

  have hsumdvd0 :
      6 ∣ 6 * Nat.totient k +
        Nat.totient (n - k) := by
    refine ⟨p - 1, ?_⟩
    omega

  have hsumMod :
      (6 * Nat.totient k +
        Nat.totient (n - k) + 6) % 6 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hsumdvd

  have hsumMod0 :
      (6 * Nat.totient k +
        Nat.totient (n - k)) % 6 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hsumdvd0

  have hgp' :
      primeCondition
        ((6 * Nat.totient k +
          Nat.totient (n - k) + 6) / 6) := by
    rw [← heq']
    exact hgp

  have hgp'' :
      primeCondition
        ((6 * Nat.totient k +
          Nat.totient (n - k)) / 6 + 1) := by
    rw [← heq'']
    exact hgp

  have hgp0 :
      primeCondition
        (Nat.totient k +
          Nat.totient (n - k) / 6 + 1) := by
    rw [← hi]
    exact hgp

  have hcast :
      (6 : ℚ) * (p : ℚ) =
        6 * (Nat.totient k : ℚ) +
          (Nat.totient (n - k) : ℚ) + 6 := by
    exact_mod_cast heq

  have hrat :
      (p : ℚ) = (Nat.totient k : ℚ) +
        (Nat.totient (n - k) : ℚ) / 6 + 1 := by
    linarith

  have heqRev := heq.symm
  have hratRev := hrat.symm
  have hiRev := hi.symm
  have heq'Rev := heq'.symm
  have heq''Rev := heq''.symm

  have hparts := hgp
  unfold primeCondition at hparts
  rcases hparts with ⟨hp, hp2, hp3⟩

  have hparts0 := hgp0
  unfold primeCondition at hparts0
  rcases hparts0 with ⟨hp0, hp20, hp30⟩

  have hparts1 := hgp'
  unfold primeCondition at hparts1
  rcases hparts1 with ⟨hp1, hp21, hp31⟩

  have hparts2 := hgp''
  unfold primeCondition at hparts2
  rcases hparts2 with ⟨hp1', hp21', hp31'⟩

  unfold P
  try dsimp only
  first
  | exact ⟨hk0, hkn, hdvd, hgp0⟩
  | exact ⟨hk0, hkn, hd, hgp0⟩
  | exact ⟨hk0, hkn, hsumdvd, hgp'⟩
  | exact ⟨hk0, hkn, hsumdvd0, hgp''⟩
  | exact ⟨hk0, hkn, hsumMod, hgp'⟩
  | exact ⟨hk0, hkn, hsumMod0, hgp''⟩
  | exact ⟨hk0, hkn, hp0, hp20, hp30⟩
  | exact ⟨hk0, hkn, hdvd, hp0, hp20, hp30⟩
  | exact ⟨hk0, hkn, hd, hp0, hp20, hp30⟩
  | exact ⟨hk0, hkn, hgp0⟩
  | exact ⟨hk0, hkn, p, heq, hgp⟩
  | exact ⟨hk0, hkn, p, heqRev, hgp⟩
  | exact ⟨hk0, hkn, p, hrat, hgp⟩
  | exact ⟨hk0, hkn, p, hratRev, hgp⟩
  | exact ⟨hk0, hkn, p, heq, hp, hp2, hp3⟩
  | exact ⟨hk0, hkn, p, heqRev, hp, hp2, hp3⟩
  | exact ⟨hk0, hkn, p, hrat, hp, hp2, hp3⟩
  | exact ⟨hk0, hkn, p, hratRev, hp, hp2, hp3⟩
  | exact ⟨hk0, hkn, p, hi, hgp⟩
  | exact ⟨hk0, hkn, p, hiRev, hgp⟩
  | exact ⟨hk0, hkn, p, hdvd, hi, hgp⟩
  | exact ⟨hk0, hkn, hdvd, p, hi, hgp⟩
  | exact ⟨hkn, hk0, hdvd, hgp0⟩
  | exact ⟨⟨hk0, hkn⟩, hdvd, hgp0⟩
  | refine ⟨hk0, hkn, p, ?_⟩
    solve_by_elim (config := { maxDepth := 10 })
      [And.intro, Eq.symm]
  | refine ⟨hk0, hkn, hdvd, p, ?_⟩
    solve_by_elim (config := { maxDepth := 10 })
      [And.intro, Eq.symm]
  | refine ⟨hk0, hkn, ?_⟩
    solve_by_elim (config := { maxDepth := 10 })
      [And.intro, Exists.intro, Eq.symm]
  | solve_by_elim (config := { maxDepth := 12 })
      [And.intro, Exists.intro, Eq.symm]
  | aesop

private theorem finite_result (n : ℕ)
    (hn : 116 < n) (hN : n ≤ 1000) :
    0 < a n := by
  let k := witness n
  let p := indexValue n k
  have hc := checked n hn hN
  change
    0 < k ∧ k < n ∧
    Nat.totient (n - k) % 6 = 0 ∧
    p ∈ goodIndices at hc
  rcases hc with ⟨hk0, hkn, hd, hm⟩

  have hgp : primeCondition p :=
    good_of_mem p hm

  have hkP : P n k :=
    predicate_of_certificate n k p hk0 hkn hd rfl hgp

  have hf : ({t : ℕ | P n t} : Set ℕ).Finite :=
    finite_predicate n

  have hne : ({t : ℕ | P n t} : Set ℕ).Nonempty := by
    refine ⟨k, ?_⟩
    change P n k
    exact hkP

  unfold a
  exact (Set.ncard_pos hf).2 hne

end A236074Finite

theorem OMA.solution :
    OMA.R_oeis_a236074_R1.H1 := by
  exact A236074Finite.finite_result
