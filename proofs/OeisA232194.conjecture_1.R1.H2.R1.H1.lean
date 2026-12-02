import OMAReductions.R_OeisA232194_conjecture_1_R1_H2_R1
import Mathlib

/-! The finite search gives one split for every integer from 121 to 1500.
Below each trial bound, coprimality with the factorial of the bound rules
out every possible divisor up to the square root. -/

namespace OMA.A232194FiniteRange

private def smallProduct : ℕ := 0x318bb256b071ffc5906f9e2f490960fb092478b30a492f049ace6e7eb10df62c00377096a916682cff832845660f5b4fd267c93789fc3aa83394f1b88e507a10efc5c9df264f000b430222108631c51b721df42d7a66f2510a686000000000000000000000000000000000000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem smallProduct_eq : smallProduct = Nat.factorial 149 := by
  decide +kernel

private def mediumProduct : ℕ := 0x53bb8e7cf449038b401d67f1ef96ee975ceb533e711160044731fd3f1cc9857623cd8cb477db9adea03f41cffbc3a956064a8ad82bee0722c8844ac0dcb523c0c9bf6e87268ecddf8b57af2eaeb7a4b7a5eca0ee90b24a65c479943ac56dff846c167b78e11b61e98acd0a7651a4c4428208c2517c5eb79abcdb616510b8ae7edaa53cfe892b54dd0d7786dd11f92a18354fe5c0ee977f61951c66c56a68f363b51a3ea67f1dade8dfd11d05a23cb4af44dfee293bf29610ede9d4e3c022af8717745717a4011526e1d8647623438fa86f61475c87132e408c2c8e53eb00561797d24199c64c9d8097d4278a1d50a5e07a55f190c9dbfa74dd3dbfeaa2738c0bc8e1a9183b8323fb49afbb3b4b75c8a6e84b80282358a02b0594de1cb99bf3074acc51a89bc2d4bf1ef8c4e8e5621d1fa584be7454e95fcde06e995e426f2fce7f66f9673b03bd974057e541299e663c6b702d74b2866041a7b0c415bfb7027b2c7618d0845e17f76cb0e17462ed80eb37d0626476b81795d4f034abccc527875bc635bda64d080c6425ed281f984aa0976b2e30be804d9f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem mediumProduct_eq : mediumProduct = Nat.factorial 499 := by
  decide +kernel

private def largeProduct : ℕ := 0x199cfddea277fd4e83a8742a23a9df631bae9a7115b0d9843e335a5ffce3aa2c652c5285bc86ef6b95c187c976521d2eb168d6d5242a836c8d87eb7d2fc23737b38549b53f33ce12c5404a7f5b3d09854c0a6d47188e4e3713ed6d50014d2ea30f3bb4f1c76e465ca3d207979faf1a5c4d61cd43cecb383dc32deea4537a1df537519daf28f158a68d74ce08d30d3276e15569504703627c44bc238b8e837c26ef53b64f474d45b1a3a3411d6dc0649673b83ac0ecf7bf90fbfc0e98f74be930ef295e2a48397760524f28f361e0950ec9ed807f84cfecb4e386da15b99fe18f7868abcab29663c76838be7f8ee35b896acf3b472c7f58ff50f46383ac363697636ebf214aea20f18a9fe46c7a543c024d1939a847c34b1fb509f6cb248be11d55734f2f205f3216e20d6531c0aefda2ff789aeafedaec1a8b3d85a669e5ac9b3d510cff23bef94be9f0b789a7e64f13ea6c1112f6081559552af156f3bc5b112154908fbacf1330057650675a680d29ae95f9629f7acf98fddcb99c12d6bbfb0544b21617f28a02efd735cba1ea393e0f0afd040b361c97780247fd4d71ce4c067187db4b6a44cdd8df8ca63e7d6e1e430afc5b9af1f5f0e16ea22cc38476aae74b1a143e9c45007195db231794567042aa02b671994ad171d999fe3b050d5c04cd5e951a409c11ca46c702436a25ee802118268141470f0f340aefa6adc6917b495792f4ce73c67a92d6f9c73d50e40cbf43c376d8548d3f4dfceb9a61c72e48deee35ea8b7b3c0caa9dd7f3be2847ebce6c5a7d6bc3c20f291b264d90928031cd9d5063bc0e0df89c2977cc98c2ba542ebbaace639ece1bdc32646c0cbf573cfded238d4f1e683ba2c5167cf731638865475e726af2c16273e2bb8c99b732dec60087acf17a07f688f28a064a28922077c14825b066b884ed778646948ccdac3f83cd60305f6fcb6d1cd25bc4afd32b9b85283b05f9f27233c7e4a1f53eb2ce95c79cf8c95aae671644cf9ce1584bd06d472e63860f824e4e59932f327522ca05881971e3cd389fc18a54bfd1a0a1083d656f500429eaba5db3eab015a10601c1cf1ed9ad72607958e503b921fe75517d1a6a36fcdb59b481010fe0ba84792146c720da0f69af87f546c3f18f95b10c10621264365432375a7fdaf94ce1d5be4bcfeb1807bad68cb9f9b56c808c0ed4b2c180c7c539cb11af9f45051672bea08d8690aa484700d38469ad4efe54ab26b29f8e3039218a54b9025a2ad36357bbe331d7479edf605123ddaeee6af7cedb0458cc6d7c77e900ec35696bca7b56eb96b4ab9bde95bcc386053de6a87509395bc58440de47cddf31a5a11070fa46c787bb65e0fd2aecb15fd14bef79ea3bf143f5199b89c888cb49ff764a2d54336d1e523024e7102de97c62535f282b5a652255ffb52621b30dd97db947515f03d231b9741e4622deca0bd38a51179004447700afc01156b163514fdaaa1a3d43739b92289c25d5c08a1bb89c28ec2d49b9d984ee0a437ade1127a6e97034dc60b4368f6fb2177a8a18c057a961db68d44835b2908df0aad018a952dbfb879174b399eb68d20f238e99cf72d02d646bcde98aeb8c21b784c91ee540fe7236fb3b524daf17d7680a4534163cbf32d94f90b219bcdf443a2a037bb9db1ecfc5b0941156c1399db97d3078a7b30f5b23b3ccff5dba623d1ac8489f3bdb4478898aebe39142ac1fb488ee4344c06e8a17d400e55a500e768ba9ef0461879b64a69eb8f6db67ad3099a9981c9f0009644f1a66a4084e3ecc56c609ea0c8bbfbba786e7b0789fbbbb7cc9d9b6e8ceec27ae8a7eaefcd4924bf7c6152ccafd0f71dafda3783887037dadf30c3952f58b8aecd7ac664ff85f24b8192044f52883a2cf8685818163769356e7b9adcdb7c71fd4c7548eaf1d75dec5adab2c5967e2ac6327667fad89097c3c119dc4fa22d14bc2da4995d6bf930bab8b412cc42bd07ce5acf450efb5f69bcfa2e1618dbe1258672fa1e46608236b6e26257063376f347097baa933492f83b4078e9408c3942d19c8f727e14db5376b5c5e8acacf302eaefccf0d5bebdd958081e08cbde486f1a1b858f2f3e6d1847350f290bcee7b4778b4078bab70e18ca0bf275642777eb8bcef8af14c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem largeProduct_eq : largeProduct = Nat.factorial 1500 := by
  decide +kernel

private theorem prime_of_certificate {p limit product : ℕ} (lower : 2 ≤ p)
    (upper : p < (limit+1)*(limit+1)) (coprime : Nat.gcd p product = 1)
    (product_eq : product = Nat.factorial limit) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lower, ?_⟩
  intro d dLower dSqrt dDvd
  have sqrtBound : p.sqrt < limit+1 := Nat.sqrt_lt.mpr upper
  have dividesProduct : d ∣ product := by
    rw [product_eq]
    exact Nat.dvd_factorial (by omega) (by omega)
  have dividesOne : d ∣ 1 := coprime ▸ Nat.dvd_gcd dDvd dividesProduct
  exact (by omega : d ≠ 1) (Nat.dvd_one.mp dividesOne)

private def data : ℕ := 0xb150d130507553b25040913130c01101d040515070b1b0113021f110f1617140f0a2f03051113105d1c1d0919021d3a5b183d051709130e09283b0f170537070f0313023305031c05141b3d0303010231442d151f0e63170513010945140510591d6d141101130c0116830947091f0d11460506090411271f0521024d060b093310ad090d230101050c0b152b1c0f19011513020f0a2b243f1ab309010201048f041d051310030a0b24010d050c13030f0a15281124631609043105370a1b01670f1901270a13202505031e0106152f093911030f07232705121b130b09173815019b04011503191128010221160f013d210d0229121d120114090319021f041703133c03010f0c2f18030733220112030a05131d0c071103012b053702470723090d3d35061f0603022313290903100f09790e1f02530d07021b07170a29141344230c1d083d0715012f03270e23151f03190517044d0207171513071451080f130715011639041d08130a110d0b09090203031d094f02171347110105450929030d0d29010b14090563040d02011f150625150707470d2f150104033413063708c90749053902050377080110091513051501032805021f0b03134f0209141d0a0b0b4f197d0117273310090307060f0133031f2c152605071f0e2b0809152503450e630101083111093f1706010e1d19010625012f010b0913221504010825040b07170e090a09090711e50105138306130d0f01011b150e450707170d0115060b11090115030d0b0701090f3111010e0916130203080f01290803133b0301020f1a83032509010e2d3f190c1314410cd109030233060b032d0e090d0d02730a29066109151f09071114130e0f091f08010711060b1d03100f1c1f084f0b21461114511d0312370507010f06290c091c110f0b140d2e4516011e09146b032b1133081709072c090b052a07035d0d0b09010b2d164d0101170913330111020702450725020d05050f1f2a13130f0a010b03011b09050319023b0d370e01041503011e030523091306130a291f3d0f0d013b1c010309057103130f2d04092107154f13570c250b130e33250d15130123061d02070b032b051427022318110501192f19130221110b100b0e0301512401032d07470907093107270a0b05091c05043d020d022f0701030d1309045b0801111d0113061f0121161d27011d050a0b24210509090106450229011d0c251315014305090817131f0e250b2101430c150505042b0913010f0341141f0515242502390e3b1c010209172f0c190221050f0711031b1023151330011a0906050c0702290901145d01090a110e0d041d0f1305192c27061d034501331e23021304093f233901170313011a030e11015b061901090105091b0a29030d0f0102030a110e130409091d17031151060b1d2510270701090f04090105144f0e170905020d0a1d04011201070b13070603050503052707021d2213051f080b040111130111040b060322330a010e1b0239071d0509160306070c010d0f0c112d150d0f071908010e0f2717030301090c230f07013b010d0633042d0329055d08090a110c1f0241041d09070205015f031501210405111510150d2302070a0f09052c09020f011306091609060102130e210a1d111b0405090b0e010a0301130301071b1f171d07010b13050f13051b010d09011d0546010903051d04130333040907130507110b0c05231b042f03051d4b1347032f02211c0504050613050515170309041b03011101010b06310e09080b093702010b110901093f0e150f010f070211041d02070e0315310c09071d1c010203041b0107110305090913170301050105052d0e0303530607040f041d0c13012f130103010d0904310309020906050e01010b011d021501150a01064f0517060102091c1501

private def witness (n : ℕ) : ℕ := (data >>> (8*(n-121))) &&& 255

private def PrimeCheck (p : ℕ) : Prop :=
  2 ≤ p ∧ p < 2253001 ∧
    (if p < 22500 then Nat.gcd p smallProduct = 1
     else if p < 250000 then Nat.gcd p mediumProduct = 1
     else Nat.gcd p largeProduct = 1)

private instance (p : ℕ) : Decidable (PrimeCheck p) := by
  unfold PrimeCheck
  infer_instance

private theorem prime_of_check {p : ℕ} (h : PrimeCheck p) : p.Prime := by
  obtain ⟨lo, hi, ht⟩ := h
  by_cases small : p < 22500
  · exact prime_of_certificate lo (by simpa using small)
      (by simpa only [if_pos small] using ht) smallProduct_eq
  · by_cases medium : p < 250000
    · exact prime_of_certificate lo (by simpa using medium)
        (by simpa only [if_neg small, if_pos medium] using ht) mediumProduct_eq
    · exact prime_of_certificate lo (by simpa using hi)
        (by simpa only [if_neg small, if_neg medium] using ht) largeProduct_eq

private def Certified (n x : ℕ) : Prop :=
  let y := n-x
  1 ≤ x ∧ x < n ∧ PrimeCheck (n*x+y) ∧ PrimeCheck (n*y-x)

private instance (n x : ℕ) : Decidable (Certified n x) := by
  unfold Certified
  infer_instance

private def Batch (group : ℕ) : Prop :=
  ∀ i : Fin 30, let n := 121+30*group+i.val
    Certified n (witness n)

private instance (group : ℕ) : Decidable (Batch group) := by
  unfold Batch
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch0 : Batch 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch1 : Batch 1 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch2 : Batch 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch3 : Batch 3 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch4 : Batch 4 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch5 : Batch 5 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch6 : Batch 6 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch7 : Batch 7 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch8 : Batch 8 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch9 : Batch 9 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch10 : Batch 10 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch11 : Batch 11 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch12 : Batch 12 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch13 : Batch 13 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch14 : Batch 14 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch15 : Batch 15 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch16 : Batch 16 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch17 : Batch 17 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch18 : Batch 18 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch19 : Batch 19 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch20 : Batch 20 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch21 : Batch 21 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch22 : Batch 22 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch23 : Batch 23 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch24 : Batch 24 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch25 : Batch 25 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch26 : Batch 26 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch27 : Batch 27 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch28 : Batch 28 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch29 : Batch 29 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch30 : Batch 30 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch31 : Batch 31 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch32 : Batch 32 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch33 : Batch 33 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch34 : Batch 34 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch35 : Batch 35 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch36 : Batch 36 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch37 : Batch 37 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch38 : Batch 38 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch39 : Batch 39 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch40 : Batch 40 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch41 : Batch 41 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch42 : Batch 42 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch43 : Batch 43 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch44 : Batch 44 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem batch45 : Batch 45 := by decide +kernel

private theorem checked (group : ℕ) (bound : group ≤ 45) : Batch group := by
  interval_cases group
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
  · exact batch30
  · exact batch31
  · exact batch32
  · exact batch33
  · exact batch34
  · exact batch35
  · exact batch36
  · exact batch37
  · exact batch38
  · exact batch39
  · exact batch40
  · exact batch41
  · exact batch42
  · exact batch43
  · exact batch44
  · exact batch45

theorem positive {n : ℕ} (lo : 120 < n) (hi : n ≤ 1500) : 0 < OeisA232194.a n := by
  let group := (n-121)/30
  let offset : Fin 30 := ⟨(n-121)%30, Nat.mod_lt _ (by decide)⟩
  have groupBound : group ≤ 45 := by dsimp only [group]; omega
  have identifies : 121+30*group+offset.val = n := by
    dsimp only [group,offset]
    have := Nat.mod_add_div (n-121) 30
    omega
  have cert := checked group groupBound offset
  change Certified (121+30*group+offset.val) (witness (121+30*group+offset.val)) at cert
  rw [identifies] at cert
  obtain ⟨hx, hxn, hp, hq⟩ := cert
  have primeP : (n*witness n+(n-witness n)).Prime := prime_of_check hp
  have primeQ : (n*(n-witness n)-witness n).Prime := prime_of_check hq
  unfold OeisA232194.a
  apply Finset.sum_pos'
  · exact fun _ _ => Nat.zero_le _
  · refine ⟨witness n, Finset.mem_Ico.mpr ⟨hx,hxn⟩, ?_⟩
    simp [primeP,primeQ]

end OMA.A232194FiniteRange

theorem OMA.solution : OMA.R_OeisA232194_conjecture_1_R1_H2_R1.H1 := by
  intro n lo hi
  exact OMA.A232194FiniteRange.positive lo hi
