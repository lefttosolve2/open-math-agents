import OMAStatements.S_mo_420028
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MO420028Direct.Cert



set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm0 : Equiv.Perm Axis where

  toFun := ![0, 1, 2]

  invFun := ![0, 1, 2]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm1 : Equiv.Perm Axis where

  toFun := ![0, 2, 1]

  invFun := ![0, 2, 1]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm2 : Equiv.Perm Axis where

  toFun := ![1, 0, 2]

  invFun := ![1, 0, 2]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm3 : Equiv.Perm Axis where

  toFun := ![1, 2, 0]

  invFun := ![2, 0, 1]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm4 : Equiv.Perm Axis where

  toFun := ![2, 0, 1]

  invFun := ![1, 2, 0]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def perm5 : Equiv.Perm Axis where

  toFun := ![2, 1, 0]

  invFun := ![2, 1, 0]

  left_inv := by intro i; fin_cases i <;> rfl

  right_inv := by intro i; fin_cases i <;> rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def getPerm : ℕ → Equiv.Perm Axis
  | 0 => perm0
  | 1 => perm1
  | 2 => perm2
  | 3 => perm3
  | 4 => perm4
  | _ => perm5

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def rotationBits : ℕ := 0x59680d154464020c8cd86972495389d1150e02a835a55951366321415a4d242c0812dbb4d76b9156a3624523815123428345b1d0c315c60282a114a00420a0aa9c865acb1542c0ac508285b94168c06c71c8d80117146186c16104ec8940088edb58
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def rotationAt (i : ℕ) : ℕ := (rotationBits >>> (3*i)) % 8


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def flipsBits : ℕ := 0x4d25a095dda5e23bb7f1e279bbcecb47917ae33d3dc3c7560b188e5bf1814590c5a5ad9d711660cd1ece82f00ccd753a53f19746181ddbb1ae777bf40398f94505c5cfb87e5f46f77c9f12ec6ca4b0a0c33c35617b8bda8d71626956c4eb7ed678ab
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def flipsAt (i : ℕ) : ℕ := (flipsBits >>> (1*i)) % 2


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def shiftBits : ℕ := 0x40601008440e0d0c81c1a130483c15fd0289412131484c2a3d1086ae99aea9446e21629e46f0d539045a0f0c87c1210d570bda7526891814ee3af4ea3307804130f52914620f0d1e269af1984c3a471487c7e290fc755249268d43e551e885064914ac4d235309044a6b2488cce47129647a211c87c3ad7418fcca41129bc92212d8fc4b396095ce24d119e49624d773bea812589d0e4d14a6cb22d218a43e06ff80cba41138e4321b4794456a3348bd124f1489c1e154693c5697288b5be8f1eabcd6335f9dc663d1387d3257152aa95b95099c5ae949905967b1ea9cd233258cc3f496095d3a6115a74ce2b95ae49ae5499020d72e3bb526430d8241edb438fd566919a4c9e2b1a8543e7b258adea93218440207a5b24b6b5358d6069b1eadcde33619e467596797d92771db4d023fadb44bad9438f5ba8f1fc052e3d84a9483054e8fb65d0f6c1d463f91aac973d60966cad932c5d4e43a5b1cb07e986d636a722d3d925d70a4c8725589290d34db33a99c2905f39f2d5e93a5184e84b309d399afca4889c6dde2952023275b59bafca96eca75e86bf2c43af1c8c26abbb456195ea6cb2e1da65af95ac49f5f6b990fd34d99447a217ea4c8148c375e62bd27b3cf63db4b64cb5566976d6db3624279b2b0643af776e9b64ab92554b11d7aeb54bf77719b1414ad9b3d023e384d35c84996d12d40d9db5ba6e6a553849aa46c9654cdb27295b45d53370bea77118950e33daddc4525236ccaa87114d4cdc372b5c66854b8af94a8fb05acefd85b2666b5538518be73a7188e83a2cdcd5c9c46956c775622a9212ba99b9258ac398ed7781d56ae5362b5c2765bb959cdf7a9c962e340ae9c85e5337cf0b77213142d8402e1c6855d391c2e97ba1978e3472f5cc895f390dcaf719f970e34cb0dd2a262ba992d878a2d7ae64fb11d0e6773e598dd79bfdfafd49b01d298613a14cc4751cd64e455319d5bdb8cd994d9792c990ebc7d5a48b4643adace37aab58eea66b75ea925f39dc4ea7bbc1e8fa6eba5eea161ba8e2ae71379d4f6793d5f6ae643b17cd0762d990ec5c335d6bb673b57acf75afda2ed74bb9f4c0693b988d678c420b0968b85e8ed79be5d4f47d319acf066365e29b623a19ee07a34dc2f53dae1caf77bbe5f6fa7e6e2df3624a7db45c52b6daee67ab6dd0f77cbe5f6e3763ddcaec7c3a1daf97b3d5f4eb77be9def47d401fefd7cbddf6fc7e3edfcfc7e3d1eafb
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def shiftAt (i : ℕ) : ℕ := (shiftBits >>> (9*i)) % 512


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def placement (i : Piece) : Placement :=
  ⟨getPerm (rotationAt i.val), fun a => decide (flipsAt (3*i.val+a.val) = 1),
   fun a => (shiftAt (3*i.val+a.val) : ℤ) - 256⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def phi (c : Cell) : ℤ := (c 0 + 2*c 1 + 4*c 2) % 2088

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def inverseBits : ℕ := 0x230260220210200241e40250271e31e11e21e000d00e1e71e500c1e600800a00900b00f01501701601201001101401308b08f08a08808908c05a08d05b08e05905e01e05c05805f01d05d01801901c01a01f01b09509309409609009209103c09703b03d03803903a03e00603f00700000500213d00100400313c13813e13a13f13916613b16416516216116002c16716302802902e02a02d02b02f0d50d60d70cb0d00ca0d10d40d20c90d30cc0cf0c80360340350cd0ce0300320310330370fd0fc0fb0f90fa0f80420fe0410ff0430460400440450471f21f31f01f41f104b1f504a1f70491f604804d04c04e04f05105305205705005405516e16a05616916d16816b24d16c16f24f24824e24c14224914324b14124a14614414014715b14515c15815915a15e15d06315f0620660650600610670645245236d45225215206d35276d25255266d06d16d506e06f06d6d60686d706b06a06906c18d18e18c18b1881897b718a18f7b57b67b00a37b10a27b20a10a47b47b30a00a60a50a70de0da0db0d90dc0d80dd0aa0ab0df0ac0a928b0ad28a0a80af0ae28928c28828d17c28e28f17b17917a1781ed17f17e17d1ec1e81ef1e91ee1ea0bb1eb0ba0b90bf0b80bc0bd0be1ae1af20e1a81ad1a920d1ac1ab1aa20820f20a20c2092ae20b2ac2ad2af2a92a80c72ab2aa0c50c60c00ed0c10ec0c40c30c20e80ee0e90eb0ea0ef4544534523073053064514503004554564573010f33040f23020f13030f40f70f00f50f610610310710110010410510212e12d12c12810f12f10e12912a12b10810c10d10a10910b1131141101111121161151177e67e47e57e07e77e111d11e11f7e21187e311911b11a11c46e46f46d12346812246b46a46912146c1201251241261271941971911951901961921931a51a41a61a11a01a71a31a23d73d53d41353d03d63d11343d23d31371301361331861311871321851801811821842cf2cd1832cc2c82ce2c91be2ca2cb1b81bd1b91bc1ba1bf1bb3b83bd3be3bf3b91ca3ba1cb3bb1c93bc1cc1ce1c81cf1cd40a40b40921540c40d40821440f40e2162102171572132112121561551501ff1511521531fe1fd1541f81f91fa1fc2e22e31fb2e42e12e62e50b72e02e70b60b50b021b0b421a0b12190b20b321f21821e21c1d721d1d41d11d01d21d61d31d549d49f49849e49c49b4994a74a64a549a4a04a11db4a41da4a24a31d81d91dc1de1dd1df1761731751771701714b71744b51724b623f4b04b34b223e4b14b423b23d23a2ef23923823c2ee2e92022e82ed2ea2012ec2062eb20020520720420323323523623023223123723445c45a45b45924324424245824145d45f45e2402562452472462542552502522512532575e35e25e427e27f5e15e027d5e65e75e527827b27a25b27925a27c25925c25825f25e25d22622322222122022422509b22709c09909a33b09d09809f33a09e33933833c33d26b33e33f26926a26d26c26826f26e2922942912952902932972962a52a62a42a32a02a12a72a22db2df2da2d82d92dd2dc2de1c71c31c61c02871c11c51c22861c428028428128328214c28514a14b14922b14822a14f14e14d22922c31f22d22822f31e22e31831c31d31a31929c31b29b29a29929829d2f329e2f229f2f12f42f62f52f02f73763773703123753133713113733743723103163143153174bc32f4ba4bb4b932e4b84be4bd3284bf32b32d32932c32a3443463423413403453433477a27a37a134a7a57a47a03497a77a634e34834d34f34c34b2732722762712703532742752773523513503543573553560770760703630740750713623610730723653603643673662ba2bb2bc2b82b963d2be2bd2bf63c32763e63f63832632563b63963a3203323243333213313223233363303373353a23343a33a43a13a03a73a635d3a535e35f35836e35a35c35936d35b36836936f36a36b36c26226526326426126026638638726738038538438238138307a07b07c0780793de3dd07d07f07e3d83df3db47f3d947d3dc47e3da47847947a47b48b47c48a48d48c48848948f4c348e4c44c14c24c038a4c53894c638b4c738838c38d38f38e4234244214ef4224ed4204ee4264e84254274ea4e94ec77a4eb77b77c77977843f77f43e77d77e43843d39243a43943c39143b3933973903953943961b51b71b61b01b43ac1b21b13aa3a91b33a83ab3ad3af3ae3cf3c83cd3ca3ce3c93cc3cb08208308408008108537b37a08708637f37937837c3e537d37e3e63e43e03e13e73e23e33f23f53f33f43f13f03f73f65065025035015045005052fc5072fb2fa2f92f842d2fd2fe2ff42c42f42842942e42a42b3b63b33b23b13b05543b43b53b755255355155555055656e55756f56856d56a56c5693ec56b3ea3eb3e93ed3e84463ef3ee4444454404424414434474dd4da4db4d94dc4d85934de5924df5915945965955904f75974f04f14f24f34f460f4f560d4f660e60960860b44c60a44b60c44844944a44e44d44f46446046146646246546346750b50f50a50850950d6ec50e50c6eb6e96ea6e84776ed4756ee4766ef4704734724744714974944924914904954934964074044024014004034ab4aa4054064ae4a94a84ac4af4ad5f65f45f75f54325f04335f24315f14345f34303c73c64374354363c03c43c14cc3c23c53c34c94c84cb4cd4ca4ce4cf51551351451651051119f51251719e19d19875f19b75e19919c19a75d75875975a4e675c4e575b4e44e04e14e24e34e74fd4fe4ff4f94f84fc4fb4fa2c32c278c78b2c72c12c078a2c42c52c67897cd78878d78e7cc7c87ce78f7cf7c95337cb5327ca53153053653451f53553751c51851e51951d51a51b52a52e52952f52852c52b52d58358758658058158453d58558253f53c53853953a53e53b41441330f41241141030e41541641730d3093085a330b30a5a15a230c5a45a05a75a64875a54864854805da4814824835d94845db5df5d85de62b5dd5dc62962a62f62c6285eb62e62d5e95ea5ec4d25e85ef5ee4d15ed4d74d54d04d34d66626634d45476615466645456606676665406655415435425445ce5cd5cc5cb5c95ca5c854e5cf54c54d54854a54954b54f70d70f70870e70c70a70955f55a70b55955e55855c55b55d39d39e39f3ff3983fe3993fd39a39c39b3f83f96273fa3fb3fc6266256205656216226235646245615665605675625637d37d67d27d17d07d45767d55777d757057457557257157365365265565165065665479f65779e79879d7992d22d379c79a2d179b2d757b2d057a57c5792d42d62d557857e57d57f58f58e58a58858958d58b58c73b73a65f73965d73865e73f65873c73d73e65965c5c765b65a5c65c05c45c55c25c15c361c61e61861d61961b61a61f68e68b68a68968868c63368d68f6326316306346376356365fb5fc5ff5fd5f86075f95fe5fa6066006046016bd6026056036bc6bf6be6436b86bb6ba6426b964164564064664464766b66a66e66966f66866d66c5ba5bb6935bc5b95be6925bd5b85bf6916946976956906966736756726716706746766836776816866826846806876c76856c26c16c06c36c66c46c57477436cd7427467416cc7407457446c86cf6ce6cb6c96ca5ad5ae5ac6de5a86df5af6dd5a95aa5ab6d86db6da6dc6d97af7a86e57ad7ae7a96e47ab7ac7aa6e06e16e76e26e66e36fa6fb6fc6f86f96ff6fe6fd72f72972872c72d72a72e72672772b7217207237247227257057027037017047007337077067357327346a27307317376a17366a46a76a06a66a56f56a36f46f66f06f771b71a6f16f26f371971871c71f74d71d71e74e74c74874974a74b74f41e41c41d41841f4197de41a7dd7d87df41b7537d97da7db7527dc7517547507577567556146176106156112b66126166132b52b72b076b2b176a2b42b32b276976d76876e76c76f6b26b46b16b66b06b36b57646b776376276176076564f76676764e64864c6497ef64a64d64b7ee7e87ed7137ea7e97ec7127eb71171071471571669f71769e69869d6995b769c69b69a5b65b57765b07755b17745b25b35b47707777717737727867847827817807857877837c27c47c37c57c17c07f67c67c77f77f57f067e7f17f37f267d7f467c67867f6797fa67a7fb7fc7f967b0e57fe7f87fd0e47ff0e60e70e07bd7be7bc0e10e30e27b87ba7b97bb7bf5d35d55d25d15d05d48158145d68165d781081181281381780e80f80d80b80880981b80a81a80c81e81881981c81f81d59f59e59d79759879679579059959a59b79159c7927938037948018048028068008056aa8076ab6ac6a96a88256ae6af6ad824826820821822823827
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def inverseAt (i : ℕ) : ℕ := (inverseBits >>> (12*i)) % 4096


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def parentBits : ℕ := 0x1047940606d57bb3dc422752b94ccf5d0c5b86857c01f2f8423c1acc94e30906d95c351c8e074b4d56d472b8d1cdf6e031b6d9643b208de773398cd80e341a4a85c3cdc4cd2bafd34ac68bb512c8601e1344a62c0952c3693b9b6bb7927996a758b28fafa3fab5c2b930a8d600c52badba5f78b04e29f592a14491310b97c931d2011ebb07a4846a123075189b77a64ec71752d0729556281107e078d020991baa8f266623bd304c3e178e86a3a138d0652231cc45714979681d4294d2c3f2a2bc60f9363b48252319342a38251a4ce6d5e22c5a8b17100a04b2e0e42e47210205e044a10cee5b2c9d42e32758901a26288ec142714204a049000d040237e0844a1e03228aaf70a0140a551e97036312200c046f381a9482b088247c1f090685904058047807
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def parentAt (i : ℕ) : ℕ := (parentBits >>> (9*i)) % 512


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def parent (i : Piece) : Fin 261 := Fin.ofNat 261 (parentAt i.val)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def pvBits : ℕ := 0xec0a02206200442e48000e4100a000bf5204c41a580190d12c31c9210202038051e03e003c06713d9a21441c4824110c6c0a42000444f4002e239ea6dc7020005008200ecab404e8f684001092001091011912840403500b84072803313082c1040
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def pvAt (i : ℕ) : ℕ := (pvBits >>> (3*i)) % 8


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def pv (i : Piece) : Fin 8 := Fin.ofNat 8 (pvAt i.val)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def cvBits : ℕ := 0xbe7f1e9d7fd273b4a77bcb9dbdecfb9143fb7ad7ed5dfbacee34ea9f9f1d3ddedbbdcdec5e75bff3b9efb9ce7753ff9b7dd9bbddbb73896bb3ad66bfea7cfa77e4f5917cdd7a9ede772eac7d7cf55ef9967e3b73cfb8ead5f7d36df5f34da9a3bee
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def cvAt (i : ℕ) : ℕ := (cvBits >>> (3*i)) % 8


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def cv (i : Piece) : Fin 8 := Fin.ofNat 8 (cvAt i.val)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def depthBits : ℕ := 0x20180a020482c202d0b0d08c0b0407440571880c8e0c340342611250542e221706c3a1c0c03c701b0f064a61f10068422214048021a070945623050904c3c170c820272e0a87a3616050ae28149387a461f01c742d13038423f021645e42180ccba351b978723b20914861a2212ca86224160ce492d0f098652a9049e3e1e944c83f319485e552209cac5b34934c0670b10070501b18cb864318c8ce4d1b17cd05e1b9a4cc6132950be5a2f964ae5624974aa5c2895080273094c843a268c468472d8504a4c2912c404f231609460239142c452090ca0481d8e048421c84844021f8f06e4e1a9a44831258c03833109002a0c0c0e4a017058c8542f170b05629080a04c090f0381c26118ec3e1d248200a663116836190305026110483c1a0103810060a
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def depthAt (i : ℕ) : ℕ := (depthBits >>> (9*i)) % 512


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def depth (i : Piece) : ℕ := depthAt i.val

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def root : Piece := 260

end MO420028Direct.Cert


namespace MO420028Direct.Cert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def code (i : Piece) (v : Voxel) : ℤ := phi (occupied placement i v)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem lookup_ok : ∀ (i : Piece) (v : Voxel),
    inverseAt (code i v).toNat = 8*i.val + v.val := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem code_inj : Function.Injective (fun iv : Piece × Voxel => code iv.1 iv.2) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ h
  change code i v = code j w at h
  have he := (lookup_ok i v).symm.trans ((congrArg (fun z : ℤ => inverseAt z.toNat) h).trans (lookup_ok j w))
  have hv := v.isLt
  have hw := w.isLt
  have hij : i.val = j.val := by omega
  have hvw : v.val = w.val := by omega
  exact Prod.ext (Fin.ext hij) (Fin.ext hvw)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem code_bounds (i : Piece) (v : Voxel) :
    0 ≤ code i v ∧ code i v < 2088 := by
  unfold code phi
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def finCode (iv : Piece × Voxel) : Fin 2088 :=
  ⟨(code iv.1 iv.2).toNat, by have := code_bounds iv.1 iv.2; omega⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem code_sur : ∀ r : ℤ, 0 ≤ r → r < 2088 →
    ∃ iv : Piece × Voxel, code iv.1 iv.2 = r := by
  intro r hr hr'
  have hinj : Function.Injective finCode := by
    intro a b h
    apply code_inj
    have he := congrArg Fin.val h
    change (code a.1 a.2).toNat = (code b.1 b.2).toNat at he
    change code a.1 a.2 = code b.1 b.2
    have := code_bounds a.1 a.2
    have := code_bounds b.1 b.2
    omega
  have hcard : Fintype.card (Piece × Voxel) = Fintype.card (Fin 2088) := by
    simp [Fintype.card_prod, Piece, Voxel]
  obtain ⟨a,ha⟩ := ((Fintype.bijective_iff_injective_and_card finCode).2 ⟨hinj,hcard⟩).2
    ⟨r.toNat,by omega⟩
  refine ⟨a,?_⟩
  have h := congrArg Fin.val ha
  change (code a.1 a.2).toNat = r.toNat at h
  have := code_bounds a.1 a.2
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private instance faceDec (x y : Cell) : Decidable (Face x y) := by unfold Face; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem tree_ok : ∀ i : Piece, i = root ∨
    depth (parent i) < depth i ∧
      Face (occupied placement (parent i) (pv i)) (occupied placement i (cv i)) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem touch_symm {i j : Piece} (h : Touch placement i j) : Touch placement j i := by
  obtain ⟨v,w,a,h,hs⟩ := h
  exact ⟨w,v,a,h.symm,fun b hb => (hs b hb).symm⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem root_paths (i : Piece) :
    Relation.ReflTransGen (Touch placement) root i ∧
    Relation.ReflTransGen (Touch placement) i root := by
  induction i using (measure depth).wf.induction with
  | h i ih =>
    rcases tree_ok i with rfl | ⟨hdepth,hface⟩
    · exact ⟨.refl,.refl⟩
    · obtain ⟨down,up⟩ := ih (parent i) hdepth
      have e : Touch placement (parent i) i := ⟨pv i,cv i,hface⟩
      exact ⟨down.tail e, up.head (touch_symm e)⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assembly_ok : Assembly placement := by
  constructor
  · intro a b h
    exact code_inj (congrArg phi h)
  · intro i j
    exact (root_paths i).2.trans (root_paths j).1

end MO420028Direct.Cert


namespace MO420028Direct.Cert

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem conditionalSolution
    (geometry : ∀ p : Piece → Placement,
      Function.Injective (fun iv : Piece × Voxel => phi (occupied p iv.1 iv.2)) →
      (∀ r : ℤ, 0 ≤ r → r < 2088 →
        ∃ iv : Piece × Voxel, phi (occupied p iv.1 iv.2) = r) →
      Tiles (solid p)) : question :=
  ⟨placement, assembly_ok, geometry placement code_inj code_sur⟩

end MO420028Direct.Cert

namespace MO420028Direct

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def color (c : Cell) : ℤ := (c 0 + 2*c 1 + 4*c 2) % 2088

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private def translation (k : Cell) : Motion :=
  ⟨1, by simp, by simp, fun a => (k a : ℝ)⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem translation_apply (k : Cell) (y : Point) (a : Axis) :
    (translation k).act y a = y a + (k a : ℝ) := by
  simp [translation, Motion.act]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private noncomputable def coordinateFloor (x : Point) : Cell := fun a => ⌊x a⌋

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem gridCell_of_mem {p : Piece → Placement} {k : Cell} {x : Point}
    (hx : x ∈ (translation k).act '' solid p)
    (hirr : ∀ a, Irrational (x a)) :
    ∃ iv : Piece × Voxel, ∀ a, coordinateFloor x a = occupied p iv.1 iv.2 a + k a := by
  rcases hx with ⟨y, ⟨i,v,hy⟩, rfl⟩
  refine ⟨⟨i,v⟩, fun a => ?_⟩
  dsimp only [coordinateFloor]
  apply Int.floor_eq_iff.mpr
  obtain ⟨hlo, hhi⟩ := hy a
  have hn := (hirr a).ne_int (occupied p i v a + k a + 1)
  rw [translation_apply] at hn ⊢
  push_cast at hn ⊢
  exact ⟨by linarith, lt_of_le_of_ne (by linarith) hn⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem kernel_shift {u k : Cell} (hk : color k = 0) :
    color (fun a => u a + k a) = color u := by
  simp only [color] at *
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem tiles_of_residues (p : Piece → Placement)
    (hinj : Function.Injective (fun iv : Piece × Voxel => color (occupied p iv.1 iv.2)))
    (hsur : ∀ r : ℤ, 0 ≤ r → r < 2088 → ∃ iv : Piece × Voxel, color (occupied p iv.1 iv.2) = r) :
    Tiles (solid p) := by
  classical
  refine ⟨translation '' {k | color k = 0}, ?_, ?_⟩
  · intro x
    let c := coordinateFloor x
    obtain ⟨iv, hcol⟩ := hsur (color c) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    let u := occupied p iv.1 iv.2
    let k : Cell := fun a => c a - u a
    have hk : color k = 0 := by
      change color u = color c at hcol
      simp only [color, k] at *
      omega
    refine ⟨translation k, ⟨k, hk, rfl⟩, (fun a => x a - (k a : ℝ)), ?_, ?_⟩
    · refine ⟨iv.1, iv.2, fun a => ?_⟩
      have h₁ := Int.floor_le (x a)
      have h₂ := Int.lt_floor_add_one (x a)
      change (u a : ℝ) ≤ x a - ((c a - u a : ℤ) : ℝ) ∧ _
      change _ ∧ x a - ((c a - u a : ℤ) : ℝ) ≤ (u a : ℝ) + 1
      change (⌊x a⌋ : ℝ) ≤ x a at h₁
      have hc : c a = ⌊x a⌋ := rfl
      rw [hc]
      push_cast
      constructor <;> linarith
    · funext a
      rw [translation_apply]
      simp
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hkl
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have denseIrr : Dense (Set.pi (Set.univ : Set Axis) (fun _ => {r : ℝ | Irrational r})) :=
      dense_pi _ (fun _ _ => dense_irrational)
    obtain ⟨z, hz, hz'⟩ := denseIrr.exists_mem_open
      (isOpen_interior.inter isOpen_interior) ⟨x, hx, hy⟩
    have hzI : ∀ a, Irrational (z a) := fun a => hz a (Set.mem_univ _)
    obtain ⟨i, hi⟩ := gridCell_of_mem (interior_subset hz'.1) hzI
    obtain ⟨j, hj⟩ := gridCell_of_mem (interior_subset hz'.2) hzI
    have eq1 : coordinateFloor z = fun a => occupied p i.1 i.2 a + k a := funext hi
    have eq2 : coordinateFloor z = fun a => occupied p j.1 j.2 a + l a := funext hj
    have hij : i = j := hinj (by
      change color (occupied p i.1 i.2) = color (occupied p j.1 j.2)
      rw [← kernel_shift (u := occupied p i.1 i.2) hk, ← eq1, eq2, kernel_shift hl])
    subst j
    apply hkl
    congr 1
    funext a
    have := hi a
    have := hj a
    omega

end MO420028Direct

namespace MO420028Direct
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem supertile_exists : question := Cert.conditionalSolution tiles_of_residues
end MO420028Direct



theorem OMA.solution : type_of% @OMA.S_mo_420028.main := MO420028Direct.supertile_exists
