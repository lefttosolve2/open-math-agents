import OMAReductions.R_OeisA109909_conjecture_R1_H2_R1

-- Credit: @zxcipo753
/-!
The least three indices giving a prime k(n-k)-1 are simultaneously bounded by
276, 296 and 374 for 2001 through 262143. Equality in the first and third bound
occurs only at 144920, and equality in the second only at 189890. The three
endpoint counts below prove that each bound is attained. Candidate indices are
packed for compact checking. The kernel verifies their ranges and certifies
primality by coprimality with an lcm containing every small possible divisor.
-/
namespace ProductPrimes

private def lcmUp : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.lcm (k+1) (lcmUp k)

private theorem dvd_lcmUp {d k : ℕ} (hd : 0 < d) (hk : d ≤ k) : d ∣ lcmUp k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : d=k+1
    · subst d; exact Nat.dvd_lcm_left .. 
    · exact (ih (by omega)).trans (Nat.dvd_lcm_right ..)

private def a100 : ℕ := 0xcce3c7d6c0f418730ed656fd0b0ed388c0
private def a1000 : ℕ := 0x3bfd01c99d32f9bf2d7478a137ab39c4e570e9600c1a386143cf5bee514292077e2ca340a92232423c5b7b0e2427b3516a021b0ab4a017e1e72506c07f1cff615d0c48c8de5c25f386cbe1e2813d21eafe9f512ebb987a0b6b33bcfb7c0eb473afd46cebed88592f41b76b8621cacb3f191e5f4c38a974fb911d791d690befc93f8efa7bfbffe5f01a2df53aedb7c4e15e8ae3dcd429d22eb375917a5fe24244405b0a514d0da596270aa98ec86085e894c17a00
private def a10000 : ℕ := 0x4d9664994a8f9f324be1231dd4f96dc8976d474492835255de199f3eb79d12f6b0d871ffe5022baebff916e1e31662a3960ec169aaaab712ec36ea46a5b0bcd5788295b827c1899f74a173401360e72749d17afebad030f4962f52b613c562806589bc7b3cae4377baef8802e2d7515db0cd28c92881b180918f1c180d1fbf67e0361538bcc6d0f6de6d6fa0188ff587a2ac693e71f5fcd4400f5e63f25c47bba83ddc0bb0582f4e42dc5518e563e992ebcd44d73568d3d307c130c3fdfbe1ff76c34183bed7ec65a7f457596a25de102335c50c1efac434fde5cb9e31769ada60b222682e0c2fbfe1c2ceafb812778c65db00ec044cbb091cd31352868f118ab3e09897491bbef1e83ea95a73bbbbb2ed92f375cc1f40f91da44a9631a1fbee20a002405feff8c1e32990aec0a1729f5a01ce00005bcf200dd09eac0377e3c6aa032f32349ad45fcf9c8c2b4f5999229c70621d7f3de514677b40d7fe84de9d94cd6dc18395facfbd77dc65fbf902435cfc8b989de732396b7b9677fbf686a56de9ce7dd8f2d7be80854c3e22315d2302b66f4aca9a112492b0d358823411bf8560837b17e5518b0df52b971f418571129dcf25810f3d788500cd6afe3c419fac276efd98215a1d24fcb38254f152d5fa2c352812d809f4fce220f6b0d783bb006fc5967a7d1918e6b537d715344974440dfeaa4c36e2209fa55f44d2c06ba76a6acba4f7441f5663d394260f6f9818954a7cbdff730a49430bd77608cbb6e95fecf4638beee30ef17adbe07dd6c2d2944e9144af7f116c143d14d6a7c0660524a427eb69d6199dd1ad6d46760d0e8e53cc5d721f49c0b27d3366a528fcf50d0f239719466ca13340958ad0994393973d09c4c41c4b85bb9173423997ae822cef85efb961c4e54b4f88eb660b0ed74b618f18586e068c6c914df35a9b6290bfd0551b696421a01e51cf1de13322aa273fb8a1499f40ca3dc2ffe81e9ee49c13e8f5f412ad460daaa91946e121e91f4b2152bc12c12215adcc1fdef4ac3fce332a5173ed69e9eea737e31ef52cc1c2814c3abd5d5c62a0eaf25c9d8146cb2251f6e41f77350dcd5399df3a87d17f5561bb5d83ffb6d58736f5dc668a6e905e520bb69d4f9bbe4de51879336fd4ee87de6927a4bb9ea48dc5656f5b73db9ab8c6d1737d78a35c940fdd019e1cf09ba00ecb842afc6cc685c229d5ba4150031eba08a0853ee8dc8c366e6c2acc1be18fbcc12085750586708e5efecf547a549da70556638ba2c025197100cdb50229429512e8212776e86df6edc4f8264406ebf5a6c86bc4d58dd01ed39f1fe04f81498416cef9cb6bff93f1fc11c67b67578d24fa7205eb1a59a103c8205eb59f76aed9fc4a96334448e692b96afff7f5c2575e5176c4b682b5b21696d0bb5a50f5d327ab29f66aad0036aa8d5d4db2cbbdee86b07e4a3c8d79170ceba9797d2db7d6e826aa8685a391b0256c856ed1306fed6a23cfb3306c075f8a2a1b68cef8d081a6bacc10367922ae77a59ba7577935a3753e6025054f598d605f12e449b2bb5b5cd53c3e4dda2f492cbc09641151be47bcc0046555cf3d48b3b201d394ef714f15406969d0653c0a1dd6cf246c1287a9e97461975bf7d0052174248f2bd243ef2e5a757d463597578f0a2dd03a0e68a9e9b43da75b45d58f075a2eaa3781e1fb6d5c0896f841759158feb15c85e5e65767c1409f030baff93565d31ea3c896f40a01636035853149070688ec1e7832cd37d8868fc98d6018bbd13e6091140d142e23019351d5fb3d14cf6320948f7003ac4e92a9d5668dc2fef6a0d3585e0371e0fb19d6e78ce321debe1031a701a01f754f8b965e204564835c15dda6fb0e26e50ce87b439e59580fe0514e0f9164011ae43c81ab53b0e52c9d06d97dbc420c6efd3c0f0df34a029cf3ef764c76a5404595708167c4c9f664746d59323eb207d656e38e9b797dc3d2ad4f281c2a297f554e3c190fb54ea516a5bbe01aca0bebaf9362f0aad9ad5724eb27054295b3bc69028a4ec4e44fa087650976ac7454e50617705270744ba29843e273c03257ffcd8035955b7e2eb9aa35544e026cf05b2c18ed1027c268558e5ce3e99abd04ce832800e40129a8b8f3887ab7e151bbcedc6743b56d906138fdbc46c92659222f06b8e07fd32ea05e57d4af462eb482bc6722bde5630f1e10f897a5d5c880cbbbddedf0b0ae95e412dded8fe3a5baef1920a3354298a0f800d7ae261363454ffbe07c27672dfc7beecd7a05e716b70a3eb97327064841b7b485bbc57f54a83bcf1b383717d84320941bff9b7a9a7247e2103b79cf617d80337667f1f8f46368ae488d76ccfa0dc76dce39cc51ee4f2ede5eb3e5a1b542dc5ea4a98cd6c9b7bec58a72852b040fd2498f69717d469d0c06ffba930e6fbe96b1819be2d985d453bc759d5095f754572d23aaee41087c0a1e8c1a7f56c0168049ed735a4260c708135fff6b58c3cfeb724ff97d03fe10480609b314072b39ce890c5a62dfa504069fac3b70e1ffa01699478717b8792000
private theorem a100_ok : a100 = lcmUp 100 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem a1000_ok : a1000 = lcmUp 1000 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem a10000_ok : a10000 = lcmUp 10000 := by decide +kernel

private theorem prime_of_check {p b m : ℕ} (hb : b=lcmUp m) (hp : 2 ≤ p)
    (hs : p < (m+1)^2) (hg : p.gcd b = 1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp,?_⟩
  intro d hd hm hdiv
  have hs' : p.sqrt < m+1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hs)
  have db : d ∣ b := hb ▸ dvd_lcmUp (by omega) (by omega)
  have bad : d ∣ 1 := hg ▸ Nat.dvd_gcd hdiv db
  have := Nat.le_of_dvd (by decide : 0 < 1) bad
  omega

private def primeTest (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime else if p < 10000 then decide (p.gcd a100 = 1)
  else if p < 1000000 then decide (p.gcd a1000 = 1)
  else decide (p < 100000000 ∧ p.gcd a10000 = 1)

private theorem primeTest_sound {p : ℕ} (h : primeTest p=true) : p.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  split at h
  · exact prime_of_check a100_ok (by omega) (by omega) (of_decide_eq_true h)
  split at h
  · exact prime_of_check a1000_ok (by omega) (by omega) (of_decide_eq_true h)
  · obtain ⟨hp,hg⟩ := of_decide_eq_true h
    exact prime_of_check a10000_ok (by omega) (by omega) hg

private def value (n k : ℕ) := k*(n-k)-1
private def search (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, start => if primeTest (value n start) then start else search n fuel (start+1)

private def triple (n : ℕ) : ℕ :=
  let a := search n 276 1
  let b := search n (296-a) (a+1)
  let c := search n (374-b) (b+1)
  a + (b <<< 9) + (c <<< 18)

private def packed (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | count+1 => packed base count ||| (triple (base+count) <<< (27*count))

private def small (n a b c : ℕ) : Prop :=
  1 ≤ a ∧ a < b ∧ b < c ∧ a ≤ 276 ∧ b ≤ 296 ∧ c ≤ 374 ∧
  (n ≠ 144920 → a < 276 ∧ c < 374) ∧ (n ≠ 189890 → b < 296)

private instance (n a b c : ℕ) : Decidable (small n a b c) := by unfold small; infer_instance

private def test (n code : ℕ) : Bool :=
  let a := code%512
  let b := (code >>> 9)%512
  let c := (code >>> 18)%512
  decide (small n a b c) && primeTest (value n a) &&
    primeTest (value n b) && primeTest (value n c)

private def block (base count data : ℕ) :=
  (List.range count).all (fun i => test (base+i) (data >>> (27*i)))

def threeSpec (n : ℕ) : Prop :=
  ∃ a b c : ℕ, small n a b c ∧ (value n a).Prime ∧ (value n b).Prime ∧ (value n c).Prime

private theorem from_block {base count data i : ℕ} (h : block base count data=true)
    (hi : i < count) : threeSpec (base+i) := by
  have hit := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨hs,ha⟩,hb⟩,hc⟩ := hit
  exact ⟨_,_,_,hs,primeTest_sound ha,primeTest_sound hb,primeTest_sound hc⟩


private def d0 : ℕ := eval% packed 2001 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h0 : block (2001+1024*0) (min 1024 (262144-(2001+1024*0))) d0=true := by decide +kernel
private def d1 : ℕ := eval% packed 3025 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h1 : block (2001+1024*1) (min 1024 (262144-(2001+1024*1))) d1=true := by decide +kernel
private def d2 : ℕ := eval% packed 4049 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h2 : block (2001+1024*2) (min 1024 (262144-(2001+1024*2))) d2=true := by decide +kernel
private def d3 : ℕ := eval% packed 5073 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h3 : block (2001+1024*3) (min 1024 (262144-(2001+1024*3))) d3=true := by decide +kernel
private def d4 : ℕ := eval% packed 6097 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h4 : block (2001+1024*4) (min 1024 (262144-(2001+1024*4))) d4=true := by decide +kernel
private def d5 : ℕ := eval% packed 7121 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h5 : block (2001+1024*5) (min 1024 (262144-(2001+1024*5))) d5=true := by decide +kernel
private def d6 : ℕ := eval% packed 8145 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h6 : block (2001+1024*6) (min 1024 (262144-(2001+1024*6))) d6=true := by decide +kernel
private def d7 : ℕ := eval% packed 9169 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h7 : block (2001+1024*7) (min 1024 (262144-(2001+1024*7))) d7=true := by decide +kernel
private def d8 : ℕ := eval% packed 10193 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h8 : block (2001+1024*8) (min 1024 (262144-(2001+1024*8))) d8=true := by decide +kernel
private def d9 : ℕ := eval% packed 11217 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h9 : block (2001+1024*9) (min 1024 (262144-(2001+1024*9))) d9=true := by decide +kernel
private def d10 : ℕ := eval% packed 12241 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h10 : block (2001+1024*10) (min 1024 (262144-(2001+1024*10))) d10=true := by decide +kernel
private def d11 : ℕ := eval% packed 13265 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h11 : block (2001+1024*11) (min 1024 (262144-(2001+1024*11))) d11=true := by decide +kernel
private def d12 : ℕ := eval% packed 14289 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h12 : block (2001+1024*12) (min 1024 (262144-(2001+1024*12))) d12=true := by decide +kernel
private def d13 : ℕ := eval% packed 15313 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h13 : block (2001+1024*13) (min 1024 (262144-(2001+1024*13))) d13=true := by decide +kernel
private def d14 : ℕ := eval% packed 16337 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h14 : block (2001+1024*14) (min 1024 (262144-(2001+1024*14))) d14=true := by decide +kernel
private def d15 : ℕ := eval% packed 17361 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h15 : block (2001+1024*15) (min 1024 (262144-(2001+1024*15))) d15=true := by decide +kernel
private def d16 : ℕ := eval% packed 18385 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h16 : block (2001+1024*16) (min 1024 (262144-(2001+1024*16))) d16=true := by decide +kernel
private def d17 : ℕ := eval% packed 19409 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h17 : block (2001+1024*17) (min 1024 (262144-(2001+1024*17))) d17=true := by decide +kernel
private def d18 : ℕ := eval% packed 20433 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h18 : block (2001+1024*18) (min 1024 (262144-(2001+1024*18))) d18=true := by decide +kernel
private def d19 : ℕ := eval% packed 21457 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h19 : block (2001+1024*19) (min 1024 (262144-(2001+1024*19))) d19=true := by decide +kernel
private def d20 : ℕ := eval% packed 22481 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h20 : block (2001+1024*20) (min 1024 (262144-(2001+1024*20))) d20=true := by decide +kernel
private def d21 : ℕ := eval% packed 23505 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h21 : block (2001+1024*21) (min 1024 (262144-(2001+1024*21))) d21=true := by decide +kernel
private def d22 : ℕ := eval% packed 24529 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h22 : block (2001+1024*22) (min 1024 (262144-(2001+1024*22))) d22=true := by decide +kernel
private def d23 : ℕ := eval% packed 25553 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h23 : block (2001+1024*23) (min 1024 (262144-(2001+1024*23))) d23=true := by decide +kernel
private def d24 : ℕ := eval% packed 26577 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h24 : block (2001+1024*24) (min 1024 (262144-(2001+1024*24))) d24=true := by decide +kernel
private def d25 : ℕ := eval% packed 27601 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h25 : block (2001+1024*25) (min 1024 (262144-(2001+1024*25))) d25=true := by decide +kernel
private def d26 : ℕ := eval% packed 28625 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h26 : block (2001+1024*26) (min 1024 (262144-(2001+1024*26))) d26=true := by decide +kernel
private def d27 : ℕ := eval% packed 29649 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h27 : block (2001+1024*27) (min 1024 (262144-(2001+1024*27))) d27=true := by decide +kernel
private def d28 : ℕ := eval% packed 30673 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h28 : block (2001+1024*28) (min 1024 (262144-(2001+1024*28))) d28=true := by decide +kernel
private def d29 : ℕ := eval% packed 31697 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h29 : block (2001+1024*29) (min 1024 (262144-(2001+1024*29))) d29=true := by decide +kernel
private def d30 : ℕ := eval% packed 32721 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h30 : block (2001+1024*30) (min 1024 (262144-(2001+1024*30))) d30=true := by decide +kernel
private def d31 : ℕ := eval% packed 33745 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h31 : block (2001+1024*31) (min 1024 (262144-(2001+1024*31))) d31=true := by decide +kernel
private def d32 : ℕ := eval% packed 34769 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h32 : block (2001+1024*32) (min 1024 (262144-(2001+1024*32))) d32=true := by decide +kernel
private def d33 : ℕ := eval% packed 35793 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h33 : block (2001+1024*33) (min 1024 (262144-(2001+1024*33))) d33=true := by decide +kernel
private def d34 : ℕ := eval% packed 36817 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h34 : block (2001+1024*34) (min 1024 (262144-(2001+1024*34))) d34=true := by decide +kernel
private def d35 : ℕ := eval% packed 37841 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h35 : block (2001+1024*35) (min 1024 (262144-(2001+1024*35))) d35=true := by decide +kernel
private def d36 : ℕ := eval% packed 38865 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h36 : block (2001+1024*36) (min 1024 (262144-(2001+1024*36))) d36=true := by decide +kernel
private def d37 : ℕ := eval% packed 39889 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h37 : block (2001+1024*37) (min 1024 (262144-(2001+1024*37))) d37=true := by decide +kernel
private def d38 : ℕ := eval% packed 40913 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h38 : block (2001+1024*38) (min 1024 (262144-(2001+1024*38))) d38=true := by decide +kernel
private def d39 : ℕ := eval% packed 41937 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h39 : block (2001+1024*39) (min 1024 (262144-(2001+1024*39))) d39=true := by decide +kernel
private def d40 : ℕ := eval% packed 42961 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h40 : block (2001+1024*40) (min 1024 (262144-(2001+1024*40))) d40=true := by decide +kernel
private def d41 : ℕ := eval% packed 43985 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h41 : block (2001+1024*41) (min 1024 (262144-(2001+1024*41))) d41=true := by decide +kernel
private def d42 : ℕ := eval% packed 45009 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h42 : block (2001+1024*42) (min 1024 (262144-(2001+1024*42))) d42=true := by decide +kernel
private def d43 : ℕ := eval% packed 46033 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h43 : block (2001+1024*43) (min 1024 (262144-(2001+1024*43))) d43=true := by decide +kernel
private def d44 : ℕ := eval% packed 47057 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h44 : block (2001+1024*44) (min 1024 (262144-(2001+1024*44))) d44=true := by decide +kernel
private def d45 : ℕ := eval% packed 48081 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h45 : block (2001+1024*45) (min 1024 (262144-(2001+1024*45))) d45=true := by decide +kernel
private def d46 : ℕ := eval% packed 49105 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h46 : block (2001+1024*46) (min 1024 (262144-(2001+1024*46))) d46=true := by decide +kernel
private def d47 : ℕ := eval% packed 50129 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h47 : block (2001+1024*47) (min 1024 (262144-(2001+1024*47))) d47=true := by decide +kernel
private def d48 : ℕ := eval% packed 51153 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h48 : block (2001+1024*48) (min 1024 (262144-(2001+1024*48))) d48=true := by decide +kernel
private def d49 : ℕ := eval% packed 52177 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h49 : block (2001+1024*49) (min 1024 (262144-(2001+1024*49))) d49=true := by decide +kernel
private def d50 : ℕ := eval% packed 53201 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h50 : block (2001+1024*50) (min 1024 (262144-(2001+1024*50))) d50=true := by decide +kernel
private def d51 : ℕ := eval% packed 54225 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h51 : block (2001+1024*51) (min 1024 (262144-(2001+1024*51))) d51=true := by decide +kernel
private def d52 : ℕ := eval% packed 55249 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h52 : block (2001+1024*52) (min 1024 (262144-(2001+1024*52))) d52=true := by decide +kernel
private def d53 : ℕ := eval% packed 56273 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h53 : block (2001+1024*53) (min 1024 (262144-(2001+1024*53))) d53=true := by decide +kernel
private def d54 : ℕ := eval% packed 57297 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h54 : block (2001+1024*54) (min 1024 (262144-(2001+1024*54))) d54=true := by decide +kernel
private def d55 : ℕ := eval% packed 58321 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h55 : block (2001+1024*55) (min 1024 (262144-(2001+1024*55))) d55=true := by decide +kernel
private def d56 : ℕ := eval% packed 59345 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h56 : block (2001+1024*56) (min 1024 (262144-(2001+1024*56))) d56=true := by decide +kernel
private def d57 : ℕ := eval% packed 60369 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h57 : block (2001+1024*57) (min 1024 (262144-(2001+1024*57))) d57=true := by decide +kernel
private def d58 : ℕ := eval% packed 61393 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h58 : block (2001+1024*58) (min 1024 (262144-(2001+1024*58))) d58=true := by decide +kernel
private def d59 : ℕ := eval% packed 62417 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h59 : block (2001+1024*59) (min 1024 (262144-(2001+1024*59))) d59=true := by decide +kernel
private def d60 : ℕ := eval% packed 63441 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h60 : block (2001+1024*60) (min 1024 (262144-(2001+1024*60))) d60=true := by decide +kernel
private def d61 : ℕ := eval% packed 64465 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h61 : block (2001+1024*61) (min 1024 (262144-(2001+1024*61))) d61=true := by decide +kernel
private def d62 : ℕ := eval% packed 65489 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h62 : block (2001+1024*62) (min 1024 (262144-(2001+1024*62))) d62=true := by decide +kernel
private def d63 : ℕ := eval% packed 66513 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h63 : block (2001+1024*63) (min 1024 (262144-(2001+1024*63))) d63=true := by decide +kernel
private def d64 : ℕ := eval% packed 67537 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h64 : block (2001+1024*64) (min 1024 (262144-(2001+1024*64))) d64=true := by decide +kernel
private def d65 : ℕ := eval% packed 68561 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h65 : block (2001+1024*65) (min 1024 (262144-(2001+1024*65))) d65=true := by decide +kernel
private def d66 : ℕ := eval% packed 69585 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h66 : block (2001+1024*66) (min 1024 (262144-(2001+1024*66))) d66=true := by decide +kernel
private def d67 : ℕ := eval% packed 70609 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h67 : block (2001+1024*67) (min 1024 (262144-(2001+1024*67))) d67=true := by decide +kernel
private def d68 : ℕ := eval% packed 71633 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h68 : block (2001+1024*68) (min 1024 (262144-(2001+1024*68))) d68=true := by decide +kernel
private def d69 : ℕ := eval% packed 72657 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h69 : block (2001+1024*69) (min 1024 (262144-(2001+1024*69))) d69=true := by decide +kernel
private def d70 : ℕ := eval% packed 73681 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h70 : block (2001+1024*70) (min 1024 (262144-(2001+1024*70))) d70=true := by decide +kernel
private def d71 : ℕ := eval% packed 74705 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h71 : block (2001+1024*71) (min 1024 (262144-(2001+1024*71))) d71=true := by decide +kernel
private def d72 : ℕ := eval% packed 75729 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h72 : block (2001+1024*72) (min 1024 (262144-(2001+1024*72))) d72=true := by decide +kernel
private def d73 : ℕ := eval% packed 76753 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h73 : block (2001+1024*73) (min 1024 (262144-(2001+1024*73))) d73=true := by decide +kernel
private def d74 : ℕ := eval% packed 77777 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h74 : block (2001+1024*74) (min 1024 (262144-(2001+1024*74))) d74=true := by decide +kernel
private def d75 : ℕ := eval% packed 78801 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h75 : block (2001+1024*75) (min 1024 (262144-(2001+1024*75))) d75=true := by decide +kernel
private def d76 : ℕ := eval% packed 79825 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h76 : block (2001+1024*76) (min 1024 (262144-(2001+1024*76))) d76=true := by decide +kernel
private def d77 : ℕ := eval% packed 80849 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h77 : block (2001+1024*77) (min 1024 (262144-(2001+1024*77))) d77=true := by decide +kernel
private def d78 : ℕ := eval% packed 81873 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h78 : block (2001+1024*78) (min 1024 (262144-(2001+1024*78))) d78=true := by decide +kernel
private def d79 : ℕ := eval% packed 82897 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h79 : block (2001+1024*79) (min 1024 (262144-(2001+1024*79))) d79=true := by decide +kernel
private def d80 : ℕ := eval% packed 83921 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h80 : block (2001+1024*80) (min 1024 (262144-(2001+1024*80))) d80=true := by decide +kernel
private def d81 : ℕ := eval% packed 84945 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h81 : block (2001+1024*81) (min 1024 (262144-(2001+1024*81))) d81=true := by decide +kernel
private def d82 : ℕ := eval% packed 85969 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h82 : block (2001+1024*82) (min 1024 (262144-(2001+1024*82))) d82=true := by decide +kernel
private def d83 : ℕ := eval% packed 86993 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h83 : block (2001+1024*83) (min 1024 (262144-(2001+1024*83))) d83=true := by decide +kernel
private def d84 : ℕ := eval% packed 88017 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h84 : block (2001+1024*84) (min 1024 (262144-(2001+1024*84))) d84=true := by decide +kernel
private def d85 : ℕ := eval% packed 89041 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h85 : block (2001+1024*85) (min 1024 (262144-(2001+1024*85))) d85=true := by decide +kernel
private def d86 : ℕ := eval% packed 90065 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h86 : block (2001+1024*86) (min 1024 (262144-(2001+1024*86))) d86=true := by decide +kernel
private def d87 : ℕ := eval% packed 91089 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h87 : block (2001+1024*87) (min 1024 (262144-(2001+1024*87))) d87=true := by decide +kernel
private def d88 : ℕ := eval% packed 92113 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h88 : block (2001+1024*88) (min 1024 (262144-(2001+1024*88))) d88=true := by decide +kernel
private def d89 : ℕ := eval% packed 93137 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h89 : block (2001+1024*89) (min 1024 (262144-(2001+1024*89))) d89=true := by decide +kernel
private def d90 : ℕ := eval% packed 94161 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h90 : block (2001+1024*90) (min 1024 (262144-(2001+1024*90))) d90=true := by decide +kernel
private def d91 : ℕ := eval% packed 95185 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h91 : block (2001+1024*91) (min 1024 (262144-(2001+1024*91))) d91=true := by decide +kernel
private def d92 : ℕ := eval% packed 96209 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h92 : block (2001+1024*92) (min 1024 (262144-(2001+1024*92))) d92=true := by decide +kernel
private def d93 : ℕ := eval% packed 97233 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h93 : block (2001+1024*93) (min 1024 (262144-(2001+1024*93))) d93=true := by decide +kernel
private def d94 : ℕ := eval% packed 98257 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h94 : block (2001+1024*94) (min 1024 (262144-(2001+1024*94))) d94=true := by decide +kernel
private def d95 : ℕ := eval% packed 99281 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h95 : block (2001+1024*95) (min 1024 (262144-(2001+1024*95))) d95=true := by decide +kernel
private def d96 : ℕ := eval% packed 100305 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h96 : block (2001+1024*96) (min 1024 (262144-(2001+1024*96))) d96=true := by decide +kernel
private def d97 : ℕ := eval% packed 101329 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h97 : block (2001+1024*97) (min 1024 (262144-(2001+1024*97))) d97=true := by decide +kernel
private def d98 : ℕ := eval% packed 102353 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h98 : block (2001+1024*98) (min 1024 (262144-(2001+1024*98))) d98=true := by decide +kernel
private def d99 : ℕ := eval% packed 103377 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h99 : block (2001+1024*99) (min 1024 (262144-(2001+1024*99))) d99=true := by decide +kernel
private def d100 : ℕ := eval% packed 104401 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h100 : block (2001+1024*100) (min 1024 (262144-(2001+1024*100))) d100=true := by decide +kernel
private def d101 : ℕ := eval% packed 105425 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h101 : block (2001+1024*101) (min 1024 (262144-(2001+1024*101))) d101=true := by decide +kernel
private def d102 : ℕ := eval% packed 106449 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h102 : block (2001+1024*102) (min 1024 (262144-(2001+1024*102))) d102=true := by decide +kernel
private def d103 : ℕ := eval% packed 107473 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h103 : block (2001+1024*103) (min 1024 (262144-(2001+1024*103))) d103=true := by decide +kernel
private def d104 : ℕ := eval% packed 108497 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h104 : block (2001+1024*104) (min 1024 (262144-(2001+1024*104))) d104=true := by decide +kernel
private def d105 : ℕ := eval% packed 109521 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h105 : block (2001+1024*105) (min 1024 (262144-(2001+1024*105))) d105=true := by decide +kernel
private def d106 : ℕ := eval% packed 110545 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h106 : block (2001+1024*106) (min 1024 (262144-(2001+1024*106))) d106=true := by decide +kernel
private def d107 : ℕ := eval% packed 111569 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h107 : block (2001+1024*107) (min 1024 (262144-(2001+1024*107))) d107=true := by decide +kernel
private def d108 : ℕ := eval% packed 112593 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h108 : block (2001+1024*108) (min 1024 (262144-(2001+1024*108))) d108=true := by decide +kernel
private def d109 : ℕ := eval% packed 113617 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h109 : block (2001+1024*109) (min 1024 (262144-(2001+1024*109))) d109=true := by decide +kernel
private def d110 : ℕ := eval% packed 114641 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h110 : block (2001+1024*110) (min 1024 (262144-(2001+1024*110))) d110=true := by decide +kernel
private def d111 : ℕ := eval% packed 115665 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h111 : block (2001+1024*111) (min 1024 (262144-(2001+1024*111))) d111=true := by decide +kernel
private def d112 : ℕ := eval% packed 116689 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h112 : block (2001+1024*112) (min 1024 (262144-(2001+1024*112))) d112=true := by decide +kernel
private def d113 : ℕ := eval% packed 117713 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h113 : block (2001+1024*113) (min 1024 (262144-(2001+1024*113))) d113=true := by decide +kernel
private def d114 : ℕ := eval% packed 118737 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h114 : block (2001+1024*114) (min 1024 (262144-(2001+1024*114))) d114=true := by decide +kernel
private def d115 : ℕ := eval% packed 119761 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h115 : block (2001+1024*115) (min 1024 (262144-(2001+1024*115))) d115=true := by decide +kernel
private def d116 : ℕ := eval% packed 120785 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h116 : block (2001+1024*116) (min 1024 (262144-(2001+1024*116))) d116=true := by decide +kernel
private def d117 : ℕ := eval% packed 121809 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h117 : block (2001+1024*117) (min 1024 (262144-(2001+1024*117))) d117=true := by decide +kernel
private def d118 : ℕ := eval% packed 122833 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h118 : block (2001+1024*118) (min 1024 (262144-(2001+1024*118))) d118=true := by decide +kernel
private def d119 : ℕ := eval% packed 123857 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h119 : block (2001+1024*119) (min 1024 (262144-(2001+1024*119))) d119=true := by decide +kernel
private def d120 : ℕ := eval% packed 124881 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h120 : block (2001+1024*120) (min 1024 (262144-(2001+1024*120))) d120=true := by decide +kernel
private def d121 : ℕ := eval% packed 125905 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h121 : block (2001+1024*121) (min 1024 (262144-(2001+1024*121))) d121=true := by decide +kernel
private def d122 : ℕ := eval% packed 126929 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h122 : block (2001+1024*122) (min 1024 (262144-(2001+1024*122))) d122=true := by decide +kernel
private def d123 : ℕ := eval% packed 127953 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h123 : block (2001+1024*123) (min 1024 (262144-(2001+1024*123))) d123=true := by decide +kernel
private def d124 : ℕ := eval% packed 128977 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h124 : block (2001+1024*124) (min 1024 (262144-(2001+1024*124))) d124=true := by decide +kernel
private def d125 : ℕ := eval% packed 130001 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h125 : block (2001+1024*125) (min 1024 (262144-(2001+1024*125))) d125=true := by decide +kernel
private def d126 : ℕ := eval% packed 131025 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h126 : block (2001+1024*126) (min 1024 (262144-(2001+1024*126))) d126=true := by decide +kernel
private def d127 : ℕ := eval% packed 132049 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h127 : block (2001+1024*127) (min 1024 (262144-(2001+1024*127))) d127=true := by decide +kernel
private def d128 : ℕ := eval% packed 133073 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h128 : block (2001+1024*128) (min 1024 (262144-(2001+1024*128))) d128=true := by decide +kernel
private def d129 : ℕ := eval% packed 134097 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h129 : block (2001+1024*129) (min 1024 (262144-(2001+1024*129))) d129=true := by decide +kernel
private def d130 : ℕ := eval% packed 135121 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h130 : block (2001+1024*130) (min 1024 (262144-(2001+1024*130))) d130=true := by decide +kernel
private def d131 : ℕ := eval% packed 136145 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h131 : block (2001+1024*131) (min 1024 (262144-(2001+1024*131))) d131=true := by decide +kernel
private def d132 : ℕ := eval% packed 137169 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h132 : block (2001+1024*132) (min 1024 (262144-(2001+1024*132))) d132=true := by decide +kernel
private def d133 : ℕ := eval% packed 138193 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h133 : block (2001+1024*133) (min 1024 (262144-(2001+1024*133))) d133=true := by decide +kernel
private def d134 : ℕ := eval% packed 139217 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h134 : block (2001+1024*134) (min 1024 (262144-(2001+1024*134))) d134=true := by decide +kernel
private def d135 : ℕ := eval% packed 140241 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h135 : block (2001+1024*135) (min 1024 (262144-(2001+1024*135))) d135=true := by decide +kernel
private def d136 : ℕ := eval% packed 141265 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h136 : block (2001+1024*136) (min 1024 (262144-(2001+1024*136))) d136=true := by decide +kernel
private def d137 : ℕ := eval% packed 142289 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h137 : block (2001+1024*137) (min 1024 (262144-(2001+1024*137))) d137=true := by decide +kernel
private def d138 : ℕ := eval% packed 143313 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h138 : block (2001+1024*138) (min 1024 (262144-(2001+1024*138))) d138=true := by decide +kernel
private def d139 : ℕ := eval% packed 144337 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h139 : block (2001+1024*139) (min 1024 (262144-(2001+1024*139))) d139=true := by decide +kernel
private def d140 : ℕ := eval% packed 145361 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h140 : block (2001+1024*140) (min 1024 (262144-(2001+1024*140))) d140=true := by decide +kernel
private def d141 : ℕ := eval% packed 146385 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h141 : block (2001+1024*141) (min 1024 (262144-(2001+1024*141))) d141=true := by decide +kernel
private def d142 : ℕ := eval% packed 147409 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h142 : block (2001+1024*142) (min 1024 (262144-(2001+1024*142))) d142=true := by decide +kernel
private def d143 : ℕ := eval% packed 148433 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h143 : block (2001+1024*143) (min 1024 (262144-(2001+1024*143))) d143=true := by decide +kernel
private def d144 : ℕ := eval% packed 149457 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h144 : block (2001+1024*144) (min 1024 (262144-(2001+1024*144))) d144=true := by decide +kernel
private def d145 : ℕ := eval% packed 150481 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h145 : block (2001+1024*145) (min 1024 (262144-(2001+1024*145))) d145=true := by decide +kernel
private def d146 : ℕ := eval% packed 151505 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h146 : block (2001+1024*146) (min 1024 (262144-(2001+1024*146))) d146=true := by decide +kernel
private def d147 : ℕ := eval% packed 152529 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h147 : block (2001+1024*147) (min 1024 (262144-(2001+1024*147))) d147=true := by decide +kernel
private def d148 : ℕ := eval% packed 153553 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h148 : block (2001+1024*148) (min 1024 (262144-(2001+1024*148))) d148=true := by decide +kernel
private def d149 : ℕ := eval% packed 154577 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h149 : block (2001+1024*149) (min 1024 (262144-(2001+1024*149))) d149=true := by decide +kernel
private def d150 : ℕ := eval% packed 155601 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h150 : block (2001+1024*150) (min 1024 (262144-(2001+1024*150))) d150=true := by decide +kernel
private def d151 : ℕ := eval% packed 156625 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h151 : block (2001+1024*151) (min 1024 (262144-(2001+1024*151))) d151=true := by decide +kernel
private def d152 : ℕ := eval% packed 157649 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h152 : block (2001+1024*152) (min 1024 (262144-(2001+1024*152))) d152=true := by decide +kernel
private def d153 : ℕ := eval% packed 158673 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h153 : block (2001+1024*153) (min 1024 (262144-(2001+1024*153))) d153=true := by decide +kernel
private def d154 : ℕ := eval% packed 159697 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h154 : block (2001+1024*154) (min 1024 (262144-(2001+1024*154))) d154=true := by decide +kernel
private def d155 : ℕ := eval% packed 160721 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h155 : block (2001+1024*155) (min 1024 (262144-(2001+1024*155))) d155=true := by decide +kernel
private def d156 : ℕ := eval% packed 161745 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h156 : block (2001+1024*156) (min 1024 (262144-(2001+1024*156))) d156=true := by decide +kernel
private def d157 : ℕ := eval% packed 162769 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h157 : block (2001+1024*157) (min 1024 (262144-(2001+1024*157))) d157=true := by decide +kernel
private def d158 : ℕ := eval% packed 163793 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h158 : block (2001+1024*158) (min 1024 (262144-(2001+1024*158))) d158=true := by decide +kernel
private def d159 : ℕ := eval% packed 164817 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h159 : block (2001+1024*159) (min 1024 (262144-(2001+1024*159))) d159=true := by decide +kernel
private def d160 : ℕ := eval% packed 165841 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h160 : block (2001+1024*160) (min 1024 (262144-(2001+1024*160))) d160=true := by decide +kernel
private def d161 : ℕ := eval% packed 166865 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h161 : block (2001+1024*161) (min 1024 (262144-(2001+1024*161))) d161=true := by decide +kernel
private def d162 : ℕ := eval% packed 167889 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h162 : block (2001+1024*162) (min 1024 (262144-(2001+1024*162))) d162=true := by decide +kernel
private def d163 : ℕ := eval% packed 168913 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h163 : block (2001+1024*163) (min 1024 (262144-(2001+1024*163))) d163=true := by decide +kernel
private def d164 : ℕ := eval% packed 169937 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h164 : block (2001+1024*164) (min 1024 (262144-(2001+1024*164))) d164=true := by decide +kernel
private def d165 : ℕ := eval% packed 170961 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h165 : block (2001+1024*165) (min 1024 (262144-(2001+1024*165))) d165=true := by decide +kernel
private def d166 : ℕ := eval% packed 171985 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h166 : block (2001+1024*166) (min 1024 (262144-(2001+1024*166))) d166=true := by decide +kernel
private def d167 : ℕ := eval% packed 173009 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h167 : block (2001+1024*167) (min 1024 (262144-(2001+1024*167))) d167=true := by decide +kernel
private def d168 : ℕ := eval% packed 174033 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h168 : block (2001+1024*168) (min 1024 (262144-(2001+1024*168))) d168=true := by decide +kernel
private def d169 : ℕ := eval% packed 175057 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h169 : block (2001+1024*169) (min 1024 (262144-(2001+1024*169))) d169=true := by decide +kernel
private def d170 : ℕ := eval% packed 176081 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h170 : block (2001+1024*170) (min 1024 (262144-(2001+1024*170))) d170=true := by decide +kernel
private def d171 : ℕ := eval% packed 177105 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h171 : block (2001+1024*171) (min 1024 (262144-(2001+1024*171))) d171=true := by decide +kernel
private def d172 : ℕ := eval% packed 178129 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h172 : block (2001+1024*172) (min 1024 (262144-(2001+1024*172))) d172=true := by decide +kernel
private def d173 : ℕ := eval% packed 179153 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h173 : block (2001+1024*173) (min 1024 (262144-(2001+1024*173))) d173=true := by decide +kernel
private def d174 : ℕ := eval% packed 180177 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h174 : block (2001+1024*174) (min 1024 (262144-(2001+1024*174))) d174=true := by decide +kernel
private def d175 : ℕ := eval% packed 181201 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h175 : block (2001+1024*175) (min 1024 (262144-(2001+1024*175))) d175=true := by decide +kernel
private def d176 : ℕ := eval% packed 182225 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h176 : block (2001+1024*176) (min 1024 (262144-(2001+1024*176))) d176=true := by decide +kernel
private def d177 : ℕ := eval% packed 183249 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h177 : block (2001+1024*177) (min 1024 (262144-(2001+1024*177))) d177=true := by decide +kernel
private def d178 : ℕ := eval% packed 184273 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h178 : block (2001+1024*178) (min 1024 (262144-(2001+1024*178))) d178=true := by decide +kernel
private def d179 : ℕ := eval% packed 185297 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h179 : block (2001+1024*179) (min 1024 (262144-(2001+1024*179))) d179=true := by decide +kernel
private def d180 : ℕ := eval% packed 186321 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h180 : block (2001+1024*180) (min 1024 (262144-(2001+1024*180))) d180=true := by decide +kernel
private def d181 : ℕ := eval% packed 187345 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h181 : block (2001+1024*181) (min 1024 (262144-(2001+1024*181))) d181=true := by decide +kernel
private def d182 : ℕ := eval% packed 188369 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h182 : block (2001+1024*182) (min 1024 (262144-(2001+1024*182))) d182=true := by decide +kernel
private def d183 : ℕ := eval% packed 189393 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h183 : block (2001+1024*183) (min 1024 (262144-(2001+1024*183))) d183=true := by decide +kernel
private def d184 : ℕ := eval% packed 190417 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h184 : block (2001+1024*184) (min 1024 (262144-(2001+1024*184))) d184=true := by decide +kernel
private def d185 : ℕ := eval% packed 191441 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h185 : block (2001+1024*185) (min 1024 (262144-(2001+1024*185))) d185=true := by decide +kernel
private def d186 : ℕ := eval% packed 192465 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h186 : block (2001+1024*186) (min 1024 (262144-(2001+1024*186))) d186=true := by decide +kernel
private def d187 : ℕ := eval% packed 193489 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h187 : block (2001+1024*187) (min 1024 (262144-(2001+1024*187))) d187=true := by decide +kernel
private def d188 : ℕ := eval% packed 194513 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h188 : block (2001+1024*188) (min 1024 (262144-(2001+1024*188))) d188=true := by decide +kernel
private def d189 : ℕ := eval% packed 195537 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h189 : block (2001+1024*189) (min 1024 (262144-(2001+1024*189))) d189=true := by decide +kernel
private def d190 : ℕ := eval% packed 196561 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h190 : block (2001+1024*190) (min 1024 (262144-(2001+1024*190))) d190=true := by decide +kernel
private def d191 : ℕ := eval% packed 197585 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h191 : block (2001+1024*191) (min 1024 (262144-(2001+1024*191))) d191=true := by decide +kernel
private def d192 : ℕ := eval% packed 198609 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h192 : block (2001+1024*192) (min 1024 (262144-(2001+1024*192))) d192=true := by decide +kernel
private def d193 : ℕ := eval% packed 199633 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h193 : block (2001+1024*193) (min 1024 (262144-(2001+1024*193))) d193=true := by decide +kernel
private def d194 : ℕ := eval% packed 200657 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h194 : block (2001+1024*194) (min 1024 (262144-(2001+1024*194))) d194=true := by decide +kernel
private def d195 : ℕ := eval% packed 201681 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h195 : block (2001+1024*195) (min 1024 (262144-(2001+1024*195))) d195=true := by decide +kernel
private def d196 : ℕ := eval% packed 202705 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h196 : block (2001+1024*196) (min 1024 (262144-(2001+1024*196))) d196=true := by decide +kernel
private def d197 : ℕ := eval% packed 203729 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h197 : block (2001+1024*197) (min 1024 (262144-(2001+1024*197))) d197=true := by decide +kernel
private def d198 : ℕ := eval% packed 204753 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h198 : block (2001+1024*198) (min 1024 (262144-(2001+1024*198))) d198=true := by decide +kernel
private def d199 : ℕ := eval% packed 205777 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h199 : block (2001+1024*199) (min 1024 (262144-(2001+1024*199))) d199=true := by decide +kernel
private def d200 : ℕ := eval% packed 206801 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h200 : block (2001+1024*200) (min 1024 (262144-(2001+1024*200))) d200=true := by decide +kernel
private def d201 : ℕ := eval% packed 207825 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h201 : block (2001+1024*201) (min 1024 (262144-(2001+1024*201))) d201=true := by decide +kernel
private def d202 : ℕ := eval% packed 208849 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h202 : block (2001+1024*202) (min 1024 (262144-(2001+1024*202))) d202=true := by decide +kernel
private def d203 : ℕ := eval% packed 209873 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h203 : block (2001+1024*203) (min 1024 (262144-(2001+1024*203))) d203=true := by decide +kernel
private def d204 : ℕ := eval% packed 210897 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h204 : block (2001+1024*204) (min 1024 (262144-(2001+1024*204))) d204=true := by decide +kernel
private def d205 : ℕ := eval% packed 211921 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h205 : block (2001+1024*205) (min 1024 (262144-(2001+1024*205))) d205=true := by decide +kernel
private def d206 : ℕ := eval% packed 212945 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h206 : block (2001+1024*206) (min 1024 (262144-(2001+1024*206))) d206=true := by decide +kernel
private def d207 : ℕ := eval% packed 213969 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h207 : block (2001+1024*207) (min 1024 (262144-(2001+1024*207))) d207=true := by decide +kernel
private def d208 : ℕ := eval% packed 214993 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h208 : block (2001+1024*208) (min 1024 (262144-(2001+1024*208))) d208=true := by decide +kernel
private def d209 : ℕ := eval% packed 216017 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h209 : block (2001+1024*209) (min 1024 (262144-(2001+1024*209))) d209=true := by decide +kernel
private def d210 : ℕ := eval% packed 217041 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h210 : block (2001+1024*210) (min 1024 (262144-(2001+1024*210))) d210=true := by decide +kernel
private def d211 : ℕ := eval% packed 218065 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h211 : block (2001+1024*211) (min 1024 (262144-(2001+1024*211))) d211=true := by decide +kernel
private def d212 : ℕ := eval% packed 219089 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h212 : block (2001+1024*212) (min 1024 (262144-(2001+1024*212))) d212=true := by decide +kernel
private def d213 : ℕ := eval% packed 220113 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h213 : block (2001+1024*213) (min 1024 (262144-(2001+1024*213))) d213=true := by decide +kernel
private def d214 : ℕ := eval% packed 221137 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h214 : block (2001+1024*214) (min 1024 (262144-(2001+1024*214))) d214=true := by decide +kernel
private def d215 : ℕ := eval% packed 222161 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h215 : block (2001+1024*215) (min 1024 (262144-(2001+1024*215))) d215=true := by decide +kernel
private def d216 : ℕ := eval% packed 223185 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h216 : block (2001+1024*216) (min 1024 (262144-(2001+1024*216))) d216=true := by decide +kernel
private def d217 : ℕ := eval% packed 224209 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h217 : block (2001+1024*217) (min 1024 (262144-(2001+1024*217))) d217=true := by decide +kernel
private def d218 : ℕ := eval% packed 225233 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h218 : block (2001+1024*218) (min 1024 (262144-(2001+1024*218))) d218=true := by decide +kernel
private def d219 : ℕ := eval% packed 226257 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h219 : block (2001+1024*219) (min 1024 (262144-(2001+1024*219))) d219=true := by decide +kernel
private def d220 : ℕ := eval% packed 227281 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h220 : block (2001+1024*220) (min 1024 (262144-(2001+1024*220))) d220=true := by decide +kernel
private def d221 : ℕ := eval% packed 228305 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h221 : block (2001+1024*221) (min 1024 (262144-(2001+1024*221))) d221=true := by decide +kernel
private def d222 : ℕ := eval% packed 229329 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h222 : block (2001+1024*222) (min 1024 (262144-(2001+1024*222))) d222=true := by decide +kernel
private def d223 : ℕ := eval% packed 230353 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h223 : block (2001+1024*223) (min 1024 (262144-(2001+1024*223))) d223=true := by decide +kernel
private def d224 : ℕ := eval% packed 231377 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h224 : block (2001+1024*224) (min 1024 (262144-(2001+1024*224))) d224=true := by decide +kernel
private def d225 : ℕ := eval% packed 232401 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h225 : block (2001+1024*225) (min 1024 (262144-(2001+1024*225))) d225=true := by decide +kernel
private def d226 : ℕ := eval% packed 233425 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h226 : block (2001+1024*226) (min 1024 (262144-(2001+1024*226))) d226=true := by decide +kernel
private def d227 : ℕ := eval% packed 234449 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h227 : block (2001+1024*227) (min 1024 (262144-(2001+1024*227))) d227=true := by decide +kernel
private def d228 : ℕ := eval% packed 235473 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h228 : block (2001+1024*228) (min 1024 (262144-(2001+1024*228))) d228=true := by decide +kernel
private def d229 : ℕ := eval% packed 236497 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h229 : block (2001+1024*229) (min 1024 (262144-(2001+1024*229))) d229=true := by decide +kernel
private def d230 : ℕ := eval% packed 237521 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h230 : block (2001+1024*230) (min 1024 (262144-(2001+1024*230))) d230=true := by decide +kernel
private def d231 : ℕ := eval% packed 238545 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h231 : block (2001+1024*231) (min 1024 (262144-(2001+1024*231))) d231=true := by decide +kernel
private def d232 : ℕ := eval% packed 239569 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h232 : block (2001+1024*232) (min 1024 (262144-(2001+1024*232))) d232=true := by decide +kernel
private def d233 : ℕ := eval% packed 240593 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h233 : block (2001+1024*233) (min 1024 (262144-(2001+1024*233))) d233=true := by decide +kernel
private def d234 : ℕ := eval% packed 241617 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h234 : block (2001+1024*234) (min 1024 (262144-(2001+1024*234))) d234=true := by decide +kernel
private def d235 : ℕ := eval% packed 242641 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h235 : block (2001+1024*235) (min 1024 (262144-(2001+1024*235))) d235=true := by decide +kernel
private def d236 : ℕ := eval% packed 243665 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h236 : block (2001+1024*236) (min 1024 (262144-(2001+1024*236))) d236=true := by decide +kernel
private def d237 : ℕ := eval% packed 244689 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h237 : block (2001+1024*237) (min 1024 (262144-(2001+1024*237))) d237=true := by decide +kernel
private def d238 : ℕ := eval% packed 245713 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h238 : block (2001+1024*238) (min 1024 (262144-(2001+1024*238))) d238=true := by decide +kernel
private def d239 : ℕ := eval% packed 246737 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h239 : block (2001+1024*239) (min 1024 (262144-(2001+1024*239))) d239=true := by decide +kernel
private def d240 : ℕ := eval% packed 247761 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h240 : block (2001+1024*240) (min 1024 (262144-(2001+1024*240))) d240=true := by decide +kernel
private def d241 : ℕ := eval% packed 248785 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h241 : block (2001+1024*241) (min 1024 (262144-(2001+1024*241))) d241=true := by decide +kernel
private def d242 : ℕ := eval% packed 249809 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h242 : block (2001+1024*242) (min 1024 (262144-(2001+1024*242))) d242=true := by decide +kernel
private def d243 : ℕ := eval% packed 250833 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h243 : block (2001+1024*243) (min 1024 (262144-(2001+1024*243))) d243=true := by decide +kernel
private def d244 : ℕ := eval% packed 251857 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h244 : block (2001+1024*244) (min 1024 (262144-(2001+1024*244))) d244=true := by decide +kernel
private def d245 : ℕ := eval% packed 252881 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h245 : block (2001+1024*245) (min 1024 (262144-(2001+1024*245))) d245=true := by decide +kernel
private def d246 : ℕ := eval% packed 253905 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h246 : block (2001+1024*246) (min 1024 (262144-(2001+1024*246))) d246=true := by decide +kernel
private def d247 : ℕ := eval% packed 254929 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h247 : block (2001+1024*247) (min 1024 (262144-(2001+1024*247))) d247=true := by decide +kernel
private def d248 : ℕ := eval% packed 255953 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h248 : block (2001+1024*248) (min 1024 (262144-(2001+1024*248))) d248=true := by decide +kernel
private def d249 : ℕ := eval% packed 256977 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h249 : block (2001+1024*249) (min 1024 (262144-(2001+1024*249))) d249=true := by decide +kernel
private def d250 : ℕ := eval% packed 258001 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h250 : block (2001+1024*250) (min 1024 (262144-(2001+1024*250))) d250=true := by decide +kernel
private def d251 : ℕ := eval% packed 259025 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h251 : block (2001+1024*251) (min 1024 (262144-(2001+1024*251))) d251=true := by decide +kernel
private def d252 : ℕ := eval% packed 260049 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h252 : block (2001+1024*252) (min 1024 (262144-(2001+1024*252))) d252=true := by decide +kernel
private def d253 : ℕ := eval% packed 261073 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h253 : block (2001+1024*253) (min 1024 (262144-(2001+1024*253))) d253=true := by decide +kernel
private def d254 : ℕ := eval% packed 262097 47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
private theorem h254 : block (2001+1024*254) (min 1024 (262144-(2001+1024*254))) d254=true := by decide +kernel
private theorem cert : ∀ i : ℕ, i < 255 → ∃ data, block (2001+1024*i) (min 1024 (262144-(2001+1024*i))) data=true
  | 0 => fun _ => ⟨d0,h0⟩
  | 1 => fun _ => ⟨d1,h1⟩
  | 2 => fun _ => ⟨d2,h2⟩
  | 3 => fun _ => ⟨d3,h3⟩
  | 4 => fun _ => ⟨d4,h4⟩
  | 5 => fun _ => ⟨d5,h5⟩
  | 6 => fun _ => ⟨d6,h6⟩
  | 7 => fun _ => ⟨d7,h7⟩
  | 8 => fun _ => ⟨d8,h8⟩
  | 9 => fun _ => ⟨d9,h9⟩
  | 10 => fun _ => ⟨d10,h10⟩
  | 11 => fun _ => ⟨d11,h11⟩
  | 12 => fun _ => ⟨d12,h12⟩
  | 13 => fun _ => ⟨d13,h13⟩
  | 14 => fun _ => ⟨d14,h14⟩
  | 15 => fun _ => ⟨d15,h15⟩
  | 16 => fun _ => ⟨d16,h16⟩
  | 17 => fun _ => ⟨d17,h17⟩
  | 18 => fun _ => ⟨d18,h18⟩
  | 19 => fun _ => ⟨d19,h19⟩
  | 20 => fun _ => ⟨d20,h20⟩
  | 21 => fun _ => ⟨d21,h21⟩
  | 22 => fun _ => ⟨d22,h22⟩
  | 23 => fun _ => ⟨d23,h23⟩
  | 24 => fun _ => ⟨d24,h24⟩
  | 25 => fun _ => ⟨d25,h25⟩
  | 26 => fun _ => ⟨d26,h26⟩
  | 27 => fun _ => ⟨d27,h27⟩
  | 28 => fun _ => ⟨d28,h28⟩
  | 29 => fun _ => ⟨d29,h29⟩
  | 30 => fun _ => ⟨d30,h30⟩
  | 31 => fun _ => ⟨d31,h31⟩
  | 32 => fun _ => ⟨d32,h32⟩
  | 33 => fun _ => ⟨d33,h33⟩
  | 34 => fun _ => ⟨d34,h34⟩
  | 35 => fun _ => ⟨d35,h35⟩
  | 36 => fun _ => ⟨d36,h36⟩
  | 37 => fun _ => ⟨d37,h37⟩
  | 38 => fun _ => ⟨d38,h38⟩
  | 39 => fun _ => ⟨d39,h39⟩
  | 40 => fun _ => ⟨d40,h40⟩
  | 41 => fun _ => ⟨d41,h41⟩
  | 42 => fun _ => ⟨d42,h42⟩
  | 43 => fun _ => ⟨d43,h43⟩
  | 44 => fun _ => ⟨d44,h44⟩
  | 45 => fun _ => ⟨d45,h45⟩
  | 46 => fun _ => ⟨d46,h46⟩
  | 47 => fun _ => ⟨d47,h47⟩
  | 48 => fun _ => ⟨d48,h48⟩
  | 49 => fun _ => ⟨d49,h49⟩
  | 50 => fun _ => ⟨d50,h50⟩
  | 51 => fun _ => ⟨d51,h51⟩
  | 52 => fun _ => ⟨d52,h52⟩
  | 53 => fun _ => ⟨d53,h53⟩
  | 54 => fun _ => ⟨d54,h54⟩
  | 55 => fun _ => ⟨d55,h55⟩
  | 56 => fun _ => ⟨d56,h56⟩
  | 57 => fun _ => ⟨d57,h57⟩
  | 58 => fun _ => ⟨d58,h58⟩
  | 59 => fun _ => ⟨d59,h59⟩
  | 60 => fun _ => ⟨d60,h60⟩
  | 61 => fun _ => ⟨d61,h61⟩
  | 62 => fun _ => ⟨d62,h62⟩
  | 63 => fun _ => ⟨d63,h63⟩
  | 64 => fun _ => ⟨d64,h64⟩
  | 65 => fun _ => ⟨d65,h65⟩
  | 66 => fun _ => ⟨d66,h66⟩
  | 67 => fun _ => ⟨d67,h67⟩
  | 68 => fun _ => ⟨d68,h68⟩
  | 69 => fun _ => ⟨d69,h69⟩
  | 70 => fun _ => ⟨d70,h70⟩
  | 71 => fun _ => ⟨d71,h71⟩
  | 72 => fun _ => ⟨d72,h72⟩
  | 73 => fun _ => ⟨d73,h73⟩
  | 74 => fun _ => ⟨d74,h74⟩
  | 75 => fun _ => ⟨d75,h75⟩
  | 76 => fun _ => ⟨d76,h76⟩
  | 77 => fun _ => ⟨d77,h77⟩
  | 78 => fun _ => ⟨d78,h78⟩
  | 79 => fun _ => ⟨d79,h79⟩
  | 80 => fun _ => ⟨d80,h80⟩
  | 81 => fun _ => ⟨d81,h81⟩
  | 82 => fun _ => ⟨d82,h82⟩
  | 83 => fun _ => ⟨d83,h83⟩
  | 84 => fun _ => ⟨d84,h84⟩
  | 85 => fun _ => ⟨d85,h85⟩
  | 86 => fun _ => ⟨d86,h86⟩
  | 87 => fun _ => ⟨d87,h87⟩
  | 88 => fun _ => ⟨d88,h88⟩
  | 89 => fun _ => ⟨d89,h89⟩
  | 90 => fun _ => ⟨d90,h90⟩
  | 91 => fun _ => ⟨d91,h91⟩
  | 92 => fun _ => ⟨d92,h92⟩
  | 93 => fun _ => ⟨d93,h93⟩
  | 94 => fun _ => ⟨d94,h94⟩
  | 95 => fun _ => ⟨d95,h95⟩
  | 96 => fun _ => ⟨d96,h96⟩
  | 97 => fun _ => ⟨d97,h97⟩
  | 98 => fun _ => ⟨d98,h98⟩
  | 99 => fun _ => ⟨d99,h99⟩
  | 100 => fun _ => ⟨d100,h100⟩
  | 101 => fun _ => ⟨d101,h101⟩
  | 102 => fun _ => ⟨d102,h102⟩
  | 103 => fun _ => ⟨d103,h103⟩
  | 104 => fun _ => ⟨d104,h104⟩
  | 105 => fun _ => ⟨d105,h105⟩
  | 106 => fun _ => ⟨d106,h106⟩
  | 107 => fun _ => ⟨d107,h107⟩
  | 108 => fun _ => ⟨d108,h108⟩
  | 109 => fun _ => ⟨d109,h109⟩
  | 110 => fun _ => ⟨d110,h110⟩
  | 111 => fun _ => ⟨d111,h111⟩
  | 112 => fun _ => ⟨d112,h112⟩
  | 113 => fun _ => ⟨d113,h113⟩
  | 114 => fun _ => ⟨d114,h114⟩
  | 115 => fun _ => ⟨d115,h115⟩
  | 116 => fun _ => ⟨d116,h116⟩
  | 117 => fun _ => ⟨d117,h117⟩
  | 118 => fun _ => ⟨d118,h118⟩
  | 119 => fun _ => ⟨d119,h119⟩
  | 120 => fun _ => ⟨d120,h120⟩
  | 121 => fun _ => ⟨d121,h121⟩
  | 122 => fun _ => ⟨d122,h122⟩
  | 123 => fun _ => ⟨d123,h123⟩
  | 124 => fun _ => ⟨d124,h124⟩
  | 125 => fun _ => ⟨d125,h125⟩
  | 126 => fun _ => ⟨d126,h126⟩
  | 127 => fun _ => ⟨d127,h127⟩
  | 128 => fun _ => ⟨d128,h128⟩
  | 129 => fun _ => ⟨d129,h129⟩
  | 130 => fun _ => ⟨d130,h130⟩
  | 131 => fun _ => ⟨d131,h131⟩
  | 132 => fun _ => ⟨d132,h132⟩
  | 133 => fun _ => ⟨d133,h133⟩
  | 134 => fun _ => ⟨d134,h134⟩
  | 135 => fun _ => ⟨d135,h135⟩
  | 136 => fun _ => ⟨d136,h136⟩
  | 137 => fun _ => ⟨d137,h137⟩
  | 138 => fun _ => ⟨d138,h138⟩
  | 139 => fun _ => ⟨d139,h139⟩
  | 140 => fun _ => ⟨d140,h140⟩
  | 141 => fun _ => ⟨d141,h141⟩
  | 142 => fun _ => ⟨d142,h142⟩
  | 143 => fun _ => ⟨d143,h143⟩
  | 144 => fun _ => ⟨d144,h144⟩
  | 145 => fun _ => ⟨d145,h145⟩
  | 146 => fun _ => ⟨d146,h146⟩
  | 147 => fun _ => ⟨d147,h147⟩
  | 148 => fun _ => ⟨d148,h148⟩
  | 149 => fun _ => ⟨d149,h149⟩
  | 150 => fun _ => ⟨d150,h150⟩
  | 151 => fun _ => ⟨d151,h151⟩
  | 152 => fun _ => ⟨d152,h152⟩
  | 153 => fun _ => ⟨d153,h153⟩
  | 154 => fun _ => ⟨d154,h154⟩
  | 155 => fun _ => ⟨d155,h155⟩
  | 156 => fun _ => ⟨d156,h156⟩
  | 157 => fun _ => ⟨d157,h157⟩
  | 158 => fun _ => ⟨d158,h158⟩
  | 159 => fun _ => ⟨d159,h159⟩
  | 160 => fun _ => ⟨d160,h160⟩
  | 161 => fun _ => ⟨d161,h161⟩
  | 162 => fun _ => ⟨d162,h162⟩
  | 163 => fun _ => ⟨d163,h163⟩
  | 164 => fun _ => ⟨d164,h164⟩
  | 165 => fun _ => ⟨d165,h165⟩
  | 166 => fun _ => ⟨d166,h166⟩
  | 167 => fun _ => ⟨d167,h167⟩
  | 168 => fun _ => ⟨d168,h168⟩
  | 169 => fun _ => ⟨d169,h169⟩
  | 170 => fun _ => ⟨d170,h170⟩
  | 171 => fun _ => ⟨d171,h171⟩
  | 172 => fun _ => ⟨d172,h172⟩
  | 173 => fun _ => ⟨d173,h173⟩
  | 174 => fun _ => ⟨d174,h174⟩
  | 175 => fun _ => ⟨d175,h175⟩
  | 176 => fun _ => ⟨d176,h176⟩
  | 177 => fun _ => ⟨d177,h177⟩
  | 178 => fun _ => ⟨d178,h178⟩
  | 179 => fun _ => ⟨d179,h179⟩
  | 180 => fun _ => ⟨d180,h180⟩
  | 181 => fun _ => ⟨d181,h181⟩
  | 182 => fun _ => ⟨d182,h182⟩
  | 183 => fun _ => ⟨d183,h183⟩
  | 184 => fun _ => ⟨d184,h184⟩
  | 185 => fun _ => ⟨d185,h185⟩
  | 186 => fun _ => ⟨d186,h186⟩
  | 187 => fun _ => ⟨d187,h187⟩
  | 188 => fun _ => ⟨d188,h188⟩
  | 189 => fun _ => ⟨d189,h189⟩
  | 190 => fun _ => ⟨d190,h190⟩
  | 191 => fun _ => ⟨d191,h191⟩
  | 192 => fun _ => ⟨d192,h192⟩
  | 193 => fun _ => ⟨d193,h193⟩
  | 194 => fun _ => ⟨d194,h194⟩
  | 195 => fun _ => ⟨d195,h195⟩
  | 196 => fun _ => ⟨d196,h196⟩
  | 197 => fun _ => ⟨d197,h197⟩
  | 198 => fun _ => ⟨d198,h198⟩
  | 199 => fun _ => ⟨d199,h199⟩
  | 200 => fun _ => ⟨d200,h200⟩
  | 201 => fun _ => ⟨d201,h201⟩
  | 202 => fun _ => ⟨d202,h202⟩
  | 203 => fun _ => ⟨d203,h203⟩
  | 204 => fun _ => ⟨d204,h204⟩
  | 205 => fun _ => ⟨d205,h205⟩
  | 206 => fun _ => ⟨d206,h206⟩
  | 207 => fun _ => ⟨d207,h207⟩
  | 208 => fun _ => ⟨d208,h208⟩
  | 209 => fun _ => ⟨d209,h209⟩
  | 210 => fun _ => ⟨d210,h210⟩
  | 211 => fun _ => ⟨d211,h211⟩
  | 212 => fun _ => ⟨d212,h212⟩
  | 213 => fun _ => ⟨d213,h213⟩
  | 214 => fun _ => ⟨d214,h214⟩
  | 215 => fun _ => ⟨d215,h215⟩
  | 216 => fun _ => ⟨d216,h216⟩
  | 217 => fun _ => ⟨d217,h217⟩
  | 218 => fun _ => ⟨d218,h218⟩
  | 219 => fun _ => ⟨d219,h219⟩
  | 220 => fun _ => ⟨d220,h220⟩
  | 221 => fun _ => ⟨d221,h221⟩
  | 222 => fun _ => ⟨d222,h222⟩
  | 223 => fun _ => ⟨d223,h223⟩
  | 224 => fun _ => ⟨d224,h224⟩
  | 225 => fun _ => ⟨d225,h225⟩
  | 226 => fun _ => ⟨d226,h226⟩
  | 227 => fun _ => ⟨d227,h227⟩
  | 228 => fun _ => ⟨d228,h228⟩
  | 229 => fun _ => ⟨d229,h229⟩
  | 230 => fun _ => ⟨d230,h230⟩
  | 231 => fun _ => ⟨d231,h231⟩
  | 232 => fun _ => ⟨d232,h232⟩
  | 233 => fun _ => ⟨d233,h233⟩
  | 234 => fun _ => ⟨d234,h234⟩
  | 235 => fun _ => ⟨d235,h235⟩
  | 236 => fun _ => ⟨d236,h236⟩
  | 237 => fun _ => ⟨d237,h237⟩
  | 238 => fun _ => ⟨d238,h238⟩
  | 239 => fun _ => ⟨d239,h239⟩
  | 240 => fun _ => ⟨d240,h240⟩
  | 241 => fun _ => ⟨d241,h241⟩
  | 242 => fun _ => ⟨d242,h242⟩
  | 243 => fun _ => ⟨d243,h243⟩
  | 244 => fun _ => ⟨d244,h244⟩
  | 245 => fun _ => ⟨d245,h245⟩
  | 246 => fun _ => ⟨d246,h246⟩
  | 247 => fun _ => ⟨d247,h247⟩
  | 248 => fun _ => ⟨d248,h248⟩
  | 249 => fun _ => ⟨d249,h249⟩
  | 250 => fun _ => ⟨d250,h250⟩
  | 251 => fun _ => ⟨d251,h251⟩
  | 252 => fun _ => ⟨d252,h252⟩
  | 253 => fun _ => ⟨d253,h253⟩
  | 254 => fun _ => ⟨d254,h254⟩
  | i+255 => by omega

theorem three_witnesses {n : ℕ} (hl : 2000<n) (hh : n<262144) : threeSpec n := by
  let q := (n-2001)/1024
  let i := (n-2001)%1024
  have hq : q < 255 := by dsimp [q]; omega
  have hi : i < min 1024 (262144-(2001+1024*q)) := by dsimp [i,q]; omega
  obtain ⟨code,check⟩ := cert q hq
  have hb := from_block check hi
  have hn : 2001+1024*q+i=n := by dsimp [q,i]; omega
  simpa only [hn] using hb


private def obstruction (n k code : ℕ) : Prop :=
  let d := (code >>> (14*k)) % 16384
  2 ≤ d ∧ d < value n k ∧ d ∣ value n k
private instance (n k code : ℕ) : Decidable (obstruction n k code) := by
  unfold obstruction
  infer_instance
private theorem obstruction_sound {n k code : ℕ} (h : obstruction n k code) : ¬ (value n k).Prime := by
  intro hp
  obtain ⟨h2,hl,hd⟩ := h
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

private def obs144920 : ℕ := 0x800500080030008005000800700080030008005000803b000800300080c70008007000800300080470008005000800300082f500080050008003000800500080250008003000800500080110008003000800700080070008003000802b00080050008003000800d000800500080030008005000800d0008003000800500082e700080030008007000801100080030008000000800500080030008007000800500080030008005000800000080030008005000800700080030008257000801300080030008011000800500080030008007000800500080030008005000803b0008003000800500080070008003000800d000802b00080030008043000800500080030008071000800500080030008005000802900080030008005000800d0008003000802b000802f0008003000800700080050008003000801100080050008003000800500080070008003000800500080130008003000800d00080490008003000800700080050008003000806b000800500080030008005000800700080030008005000800d0008003000804f0008007000800300080ad000800500080030008029000800500080030008005000801100080030008005000802b0008003000800700080070008003000802f00080050008003000801300080050008003000800500080430008003000800500080110008003000800700080530008003000800d000800500080030008007000800500080030008005000801300080030008005000800700080030008011000800d0008003000802f0008005000800300080070008005000800300080050008013000800300080050008007000800300083fb00080110008003000800d000800500080030008047000800500080030008005000803b000800300080050008000
private theorem ch144920 : (List.range 374).all (fun k => decide (k=0 ∨ k=276 ∨ k=290 ∨ obstruction 144920 k obs144920)) = true := by decide +kernel
theorem early_144920 {k : ℕ} (hk : 1 ≤ k) (hb : k < 374) (hp : (value 144920 k).Prime) : k=276 ∨ k=290 := by
  have check := List.all_eq_true.mp ch144920 k (List.mem_range.mpr hb)
  simp only [decide_eq_true_eq] at check
  rcases check with h|h0|h1|h
  · omega
  · omega
  · omega
  · exact (obstruction_sound h hp).elim
private def obs189890 : ℕ := 0x805300080030008007000800500080030008185000800500080030008005000800700080030008005000800b0008003000800b00080070008003000801d000800500080030008017000800500080030008005000804f00080030008005000862f0008003000800700080070008003000800d00080050008003000800d000800500080030008005000802b00080030008005000801f00080030008007000800b0008003000800b0008005000800300080070008005000800300080050008e9b000800300080050008007000800300087730008011000800300080b3000800500080030008007000800500080030008005000800b0008003000800500080070008003000800d000801d0008003000801100080050008003000800b000800500080030008005000800d00080030008005000800d0008003000800b00080d3000800300080070008005000800300080ad000800500080030008005000800700080030008005000800b0008003000801d000801f0008003000800700080050008003000800d00080050008003000800500080070008003000800500080430008003000809500080070008003000800b00080050008003000802b00080050008003000800500080e30008003000800500080110008003000800700080070008003000869d000800500080030008000000800500080030008005000800b000800300080050008000
private theorem ch189890 : (List.range 296).all (fun k => decide (k=0 ∨ k=14 ∨ obstruction 189890 k obs189890)) = true := by decide +kernel
theorem early_189890 {k : ℕ} (hk : 1 ≤ k) (hb : k < 296) (hp : (value 189890 k).Prime) : k=14 := by
  have check := List.all_eq_true.mp ch189890 k (List.mem_range.mpr hb)
  simp only [decide_eq_true_eq] at check
  rcases check with h|h0|h
  · omega
  · omega
  · exact (obstruction_sound h hp).elim

end ProductPrimes

theorem OMA.solution : OMA.R_OeisA109909_conjecture_R1_H2_R1.H1 := by
  intro n hl hh
  obtain ⟨a,b,c,small,ha,_,_⟩ := ProductPrimes.three_witnesses hl hh
  exact ⟨a, Finset.mem_Icc.mpr ⟨small.1,small.2.2.2.1⟩,ha⟩
