/-
Erdős Problem #677 — Zero-Subgoal Leaf Closing High-m Quadratic Strip in [2^31, 3127438732]
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1
import Mathlib

-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

namespace Erdos677HighMFiniteBand2pow30To2pow32

open Finset Nat

-- =============================================================================
-- SECTION 1: SINGLE PRIMORIAL-GCD PRIMALITY CERTIFIER UP TO 65537^2 = 4295098369
-- =============================================================================

private def primorial257 : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

private def primorial1021 : ℕ := 0x2e16ef8db13d17ba0ec495ac94af7e32d212746d9b4b7889e510c254a3b5453e323574996aff05e586dde9e4d3d333f02f02316fd2d33be863f2acc52b578c6420624735fcf67b4aaa9a48b7d593de5fcaf81a676c34ad5e6804c7762b9498cd074d21d4348213a5e96d6a1ef86f541e6e67067afbf79a8d4ff24428876b8b7cd0e48dd6dc90b49c3a845b5c3d719424bf75ba7dd9718f121c4afc90a5c91ec1539a965ba6cf44298447c515eb58b0e9a

private def primorial65537 : ℕ := 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

private def fastPrime65537 (p : ℕ) : Bool :=
  decide (65537 ≤ p) && decide (p < 4295098369) && (Nat.gcd p primorial65537 == 1)

private lemma minFac_mul_self_le {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ p.Prime) :
    p.minFac * p.minFac ≤ p := by
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hmul : p / q * q = p := Nat.div_mul_cancel hq_dvd
  have hdiv2 : 2 ≤ p / q := by
    have h1 : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
    have hne1 : 1 ≠ p / q := by
      intro h
      rw [← h, one_mul] at hmul
      exact hnp (hmul ▸ hq_prime)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 hne1)
  have hdiv_dvd : p / q ∣ p := ⟨q, hmul.symm⟩
  have hq_le : q ≤ p / q := Nat.minFac_le_of_dvd hdiv2 hdiv_dvd
  have hsq : q * q ≤ p / q * q := Nat.mul_le_mul_right q hq_le
  simpa [hmul] using hsq

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ d ∈ L, q ∣ d := by
  intro L
  induction L with
  | nil =>
      intro h
      simp only [List.prod_nil] at h
      exact absurd h hq.not_dvd_one
  | cons a t ih =>
      intro h
      simp only [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with ha | ht
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨d, hd, hqd⟩ := ih ht
        exact ⟨d, by simp [hd], hqd⟩

private lemma primorial257_eq_prod :
    primorial257 = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).prod := by
  decide

private lemma gcd_primorial257_eq_one {q : ℕ} (hq : q.Prime) (hge : 257 ≤ q) :
    Nat.gcd q primorial257 = 1 := by
  rcases hq.eq_one_or_self_of_dvd (Nat.gcd q primorial257) (Nat.gcd_dvd_left q primorial257) with h1 | hqeq
  · exact h1
  · have hdvd : q ∣ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).prod := by
      rw [← primorial257_eq_prod, ← hqeq]
      exact Nat.gcd_dvd_right q primorial257
    obtain ⟨d, hd_mem, hqd⟩ := prime_dvd_list_prod hq _ hdvd
    have hd_bounds : 0 < d ∧ d < 257 :=
      (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ), 0 < x ∧ x < 257) d hd_mem
    have hq_le : q ≤ d := Nat.le_of_dvd hd_bounds.1 hqd
    omega

private lemma prime_lt_257_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 257) :
    q ∣ primorial65537 := by
  have hok : ∀ j : Fin 257,
      (2 ≤ j.1 ∧ (j.1 ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), j.1 % d ≠ 0)) →
      primorial65537 % j.1 = 0 := by
    decide +kernel
  have hcond : 2 ≤ q ∧ (q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) ∨ ∀ d ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), q % d ≠ 0) := by
    refine ⟨hq.two_le, ?_⟩
    by_cases h13 : q ≤ 13
    · left
      have h2 : 2 ≤ q := hq.two_le
      have h4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h6 : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h8 : q ≠ 8 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h10 : q ≠ 10 := fun h => absurd (h ▸ hq) (by decide +kernel)
      have h12 : q ≠ 12 := fun h => absurd (h ▸ hq) (by decide +kernel)
      rcases (by omega : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · right
      intro d hd h0
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hd_bounds : 2 ≤ d ∧ d ≤ 13 :=
        (by decide : ∀ x ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), 2 ≤ x ∧ x ≤ 13) d hd
      rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  exact Nat.dvd_of_mod_eq_zero (hok ⟨q, hlt⟩ hcond)

private abbrev PD (a b : ℕ) : Prop :=
  ∀ {q : ℕ}, a ≤ q → q < b → Nat.gcd q primorial257 = 1 → q ∣ primorial65537

private lemma pchunk (a w : ℕ)
    (h : ∀ j : Fin w, Nat.gcd (a + j.1) primorial257 = 1 → primorial65537 % (a + j.1) = 0) :
    PD a (a + w) := by
  intro q ha hb hgcd
  have hqeq : a + (q - a) = q := by omega
  have hres := h ⟨q - a, by omega⟩
  dsimp only at hres
  rw [hqeq] at hres
  exact Nat.dvd_of_mod_eq_zero (hres hgcd)

private lemma pm {a b c : ℕ} (h1 : PD a b) (h2 : PD b c) : PD a c := by
  intro q ha hc hgcd
  by_cases hb : q < b
  · exact h1 ha hb hgcd
  · exact h2 (by omega) hc hgcd

private lemma pm8 {a b c d e f g h i : ℕ}
    (h1 : PD a b) (h2 : PD b c) (h3 : PD c d) (h4 : PD d e)
    (h5 : PD e f) (h6 : PD f g) (h7 : PD g h) (h8 : PD h i) : PD a i :=
  pm (pm (pm h1 h2) (pm h3 h4)) (pm (pm h5 h6) (pm h7 h8))

set_option maxRecDepth 4096 in
private lemma s1 : PD 257 769 := pchunk 257 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s2 : PD 769 1281 := pchunk 769 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s3 : PD 1281 1793 := pchunk 1281 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s4 : PD 1793 2305 := pchunk 1793 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s5 : PD 2305 2817 := pchunk 2305 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s6 : PD 2817 3329 := pchunk 2817 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s7 : PD 3329 3841 := pchunk 3329 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s8 : PD 3841 4353 := pchunk 3841 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s9 : PD 4353 4865 := pchunk 4353 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s10 : PD 4865 5377 := pchunk 4865 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s11 : PD 5377 5889 := pchunk 5377 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s12 : PD 5889 6401 := pchunk 5889 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s13 : PD 6401 6913 := pchunk 6401 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s14 : PD 6913 7425 := pchunk 6913 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s15 : PD 7425 7937 := pchunk 7425 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s16 : PD 7937 8449 := pchunk 7937 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s17 : PD 8449 8961 := pchunk 8449 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s18 : PD 8961 9473 := pchunk 8961 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s19 : PD 9473 9985 := pchunk 9473 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s20 : PD 9985 10497 := pchunk 9985 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s21 : PD 10497 11009 := pchunk 10497 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s22 : PD 11009 11521 := pchunk 11009 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s23 : PD 11521 12033 := pchunk 11521 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s24 : PD 12033 12545 := pchunk 12033 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s25 : PD 12545 13057 := pchunk 12545 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s26 : PD 13057 13569 := pchunk 13057 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s27 : PD 13569 14081 := pchunk 13569 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s28 : PD 14081 14593 := pchunk 14081 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s29 : PD 14593 15105 := pchunk 14593 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s30 : PD 15105 15617 := pchunk 15105 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s31 : PD 15617 16129 := pchunk 15617 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s32 : PD 16129 16641 := pchunk 16129 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s33 : PD 16641 17153 := pchunk 16641 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s34 : PD 17153 17665 := pchunk 17153 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s35 : PD 17665 18177 := pchunk 17665 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s36 : PD 18177 18689 := pchunk 18177 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s37 : PD 18689 19201 := pchunk 18689 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s38 : PD 19201 19713 := pchunk 19201 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s39 : PD 19713 20225 := pchunk 19713 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s40 : PD 20225 20737 := pchunk 20225 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s41 : PD 20737 21249 := pchunk 20737 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s42 : PD 21249 21761 := pchunk 21249 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s43 : PD 21761 22273 := pchunk 21761 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s44 : PD 22273 22785 := pchunk 22273 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s45 : PD 22785 23297 := pchunk 22785 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s46 : PD 23297 23809 := pchunk 23297 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s47 : PD 23809 24321 := pchunk 23809 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s48 : PD 24321 24833 := pchunk 24321 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s49 : PD 24833 25345 := pchunk 24833 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s50 : PD 25345 25857 := pchunk 25345 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s51 : PD 25857 26369 := pchunk 25857 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s52 : PD 26369 26881 := pchunk 26369 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s53 : PD 26881 27393 := pchunk 26881 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s54 : PD 27393 27905 := pchunk 27393 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s55 : PD 27905 28417 := pchunk 27905 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s56 : PD 28417 28929 := pchunk 28417 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s57 : PD 28929 29441 := pchunk 28929 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s58 : PD 29441 29953 := pchunk 29441 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s59 : PD 29953 30465 := pchunk 29953 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s60 : PD 30465 30977 := pchunk 30465 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s61 : PD 30977 31489 := pchunk 30977 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s62 : PD 31489 32001 := pchunk 31489 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s63 : PD 32001 32513 := pchunk 32001 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s64 : PD 32513 33025 := pchunk 32513 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s65 : PD 33025 33537 := pchunk 33025 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s66 : PD 33537 34049 := pchunk 33537 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s67 : PD 34049 34561 := pchunk 34049 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s68 : PD 34561 35073 := pchunk 34561 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s69 : PD 35073 35585 := pchunk 35073 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s70 : PD 35585 36097 := pchunk 35585 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s71 : PD 36097 36609 := pchunk 36097 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s72 : PD 36609 37121 := pchunk 36609 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s73 : PD 37121 37633 := pchunk 37121 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s74 : PD 37633 38145 := pchunk 37633 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s75 : PD 38145 38657 := pchunk 38145 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s76 : PD 38657 39169 := pchunk 38657 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s77 : PD 39169 39681 := pchunk 39169 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s78 : PD 39681 40193 := pchunk 39681 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s79 : PD 40193 40705 := pchunk 40193 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s80 : PD 40705 41217 := pchunk 40705 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s81 : PD 41217 41729 := pchunk 41217 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s82 : PD 41729 42241 := pchunk 41729 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s83 : PD 42241 42753 := pchunk 42241 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s84 : PD 42753 43265 := pchunk 42753 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s85 : PD 43265 43777 := pchunk 43265 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s86 : PD 43777 44289 := pchunk 43777 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s87 : PD 44289 44801 := pchunk 44289 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s88 : PD 44801 45313 := pchunk 44801 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s89 : PD 45313 45825 := pchunk 45313 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s90 : PD 45825 46337 := pchunk 45825 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s91 : PD 46337 46849 := pchunk 46337 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s92 : PD 46849 47361 := pchunk 46849 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s93 : PD 47361 47873 := pchunk 47361 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s94 : PD 47873 48385 := pchunk 47873 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s95 : PD 48385 48897 := pchunk 48385 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s96 : PD 48897 49409 := pchunk 48897 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s97 : PD 49409 49921 := pchunk 49409 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s98 : PD 49921 50433 := pchunk 49921 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s99 : PD 50433 50945 := pchunk 50433 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s100 : PD 50945 51457 := pchunk 50945 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s101 : PD 51457 51969 := pchunk 51457 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s102 : PD 51969 52481 := pchunk 51969 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s103 : PD 52481 52993 := pchunk 52481 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s104 : PD 52993 53505 := pchunk 52993 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s105 : PD 53505 54017 := pchunk 53505 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s106 : PD 54017 54529 := pchunk 54017 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s107 : PD 54529 55041 := pchunk 54529 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s108 : PD 55041 55553 := pchunk 55041 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s109 : PD 55553 56065 := pchunk 55553 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s110 : PD 56065 56577 := pchunk 56065 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s111 : PD 56577 57089 := pchunk 56577 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s112 : PD 57089 57601 := pchunk 57089 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s113 : PD 57601 58113 := pchunk 57601 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s114 : PD 58113 58625 := pchunk 58113 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s115 : PD 58625 59137 := pchunk 58625 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s116 : PD 59137 59649 := pchunk 59137 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s117 : PD 59649 60161 := pchunk 59649 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s118 : PD 60161 60673 := pchunk 60161 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s119 : PD 60673 61185 := pchunk 60673 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s120 : PD 61185 61697 := pchunk 61185 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s121 : PD 61697 62209 := pchunk 61697 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s122 : PD 62209 62721 := pchunk 62209 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s123 : PD 62721 63233 := pchunk 62721 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s124 : PD 63233 63745 := pchunk 63233 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s125 : PD 63745 64257 := pchunk 63745 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s126 : PD 64257 64769 := pchunk 64257 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s127 : PD 64769 65281 := pchunk 64769 512 (by decide +kernel)
set_option maxRecDepth 4096 in
private lemma s128 : PD 65281 65537 := pchunk 65281 256 (by decide +kernel)

private lemma all_sp_257_to_65537 : PD 257 65537 :=
  pm (pm8 (pm8 s1 s2 s3 s4 s5 s6 s7 s8) (pm8 s9 s10 s11 s12 s13 s14 s15 s16) (pm8 s17 s18 s19 s20
    s21 s22 s23 s24) (pm8 s25 s26 s27 s28 s29 s30 s31 s32) (pm8 s33 s34 s35 s36 s37 s38 s39 s40)
    (pm8 s41 s42 s43 s44 s45 s46 s47 s48) (pm8 s49 s50 s51 s52 s53 s54 s55 s56) (pm8 s57 s58 s59 s60
    s61 s62 s63 s64)) (pm8 (pm8 s65 s66 s67 s68 s69 s70 s71 s72) (pm8 s73 s74 s75 s76 s77 s78 s79
    s80) (pm8 s81 s82 s83 s84 s85 s86 s87 s88) (pm8 s89 s90 s91 s92 s93 s94 s95 s96) (pm8 s97 s98
    s99 s100 s101 s102 s103 s104) (pm8 s105 s106 s107 s108 s109 s110 s111 s112) (pm8 s113 s114 s115
    s116 s117 s118 s119 s120) (pm8 s121 s122 s123 s124 s125 s126 s127 s128))

private lemma prime_lt_65537_dvd_primorial {q : ℕ} (hq : q.Prime) (hlt : q < 65537) :
    q ∣ primorial65537 := by
  by_cases h257 : q < 257
  · exact prime_lt_257_dvd_primorial hq h257
  · exact all_sp_257_to_65537 (by omega) hlt (gcd_primorial257_eq_one hq (by omega))

private lemma fast_prime_ge_65537_sound {p : ℕ} (hp : fastPrime65537 p = true) : p.Prime := by
  unfold fastPrime65537 at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨⟨hge, hlt⟩, hg⟩
  have hp2 : 2 ≤ p := by omega
  by_contra hnp
  have hsq := minFac_mul_self_le hp2 hnp
  have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_lt : p.minFac < 65537 := by nlinarith
  have hdvdP := prime_lt_65537_dvd_primorial hq_prime hq_lt
  exact hq_prime.not_dvd_one (hg ▸ Nat.dvd_gcd hq_dvd hdvdP)

-- =============================================================================
-- SECTION 2: COMPACT PRIME-WITNESS DELTA-LADDER ENGINE AND BLOCK-LCM CLOSURE
-- =============================================================================

private lemma bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa [Bool.and_eq_true] using h

private def deltaStep (a d : ℕ) : Bool :=
  fastPrime65537 (a + d) && decide (0 < d) && decide (4 * (d - 1) ^ 2 < a)

private def findStep (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d =>
      match (Nat.gcd (a + d) primorial1021 == 1) && deltaStep a d with
      | true => d
      | false => findStep a fuel (d - 2)

private lemma findStep_sound (a : ℕ) :
    ∀ (fuel d : ℕ), 0 < findStep a fuel d → deltaStep a (findStep a fuel d) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hpos
      simp only [findStep] at hpos
      omega
  | succ f ih =>
      intro d
      unfold findStep
      cases hcond : ((Nat.gcd (a + d) primorial1021 == 1) && deltaStep a d) with
      | true =>
          intro _
          exact (bool_and_mp hcond).2
      | false =>
          intro hpos
          exact ih (d - 2) hpos

private def runAuto (d0 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | count + 1, lo =>
      match findStep lo 128 d0 with
      | 0 => 0
      | d + 1 => runAuto d0 count (lo + (d + 1))

private lemma runAuto_sound (d0 : ℕ) :
    ∀ (count lo hi : ℕ),
      runAuto d0 count lo = hi →
      ∀ m, lo ≤ m → m < hi →
      ∃ x d, deltaStep x d = true ∧ x ≤ m ∧ m < x + d := by
  intro count
  induction count with
  | zero =>
      intro lo hi hrun m hlo hhi
      simp only [runAuto] at hrun
      omega
  | succ c ih =>
      intro lo hi
      unfold runAuto
      cases hd : findStep lo 128 d0 with
      | zero =>
          intro hrun m _ hhi
          have h0 : 0 = hi := hrun
          omega
      | succ d' =>
          intro hrun m hlo hhi
          have hpos : 0 < findStep lo 128 d0 := by
            rw [hd]
            exact Nat.succ_pos d'
          have hstep : deltaStep lo (d' + 1) = true := by
            have hs := findStep_sound lo 128 d0 hpos
            rw [hd] at hs
            exact hs
          rcases lt_or_ge m (lo + (d' + 1)) with hlt | hge
          · exact ⟨lo, d' + 1, hstep, hlo, hlt⟩
          · exact ih (lo + (d' + 1)) hi hrun m hge hhi

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : p ∣ a * b := dvd_trans h (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    exact hp.dvd_mul.mp hmul
  · intro h
    rcases h with ha | hb
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma prime_dvd_finset_lcm_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ s.lcm id ↔ ∃ y ∈ s, p ∣ y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hp.not_dvd_one]
  | insert a s ha ih =>
      rw [Finset.lcm_insert]
      change p ∣ Nat.lcm a (s.lcm id) ↔ ∃ y ∈ insert a s, p ∣ y
      rw [prime_dvd_lcm_iff hp, ih]
      constructor
      · intro h
        rcases h with hpa | ⟨y, hy, hpy⟩
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hpy⟩
      · intro h
        rcases h with ⟨y, hy, hpy⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact Or.inl hpy
        · exact Or.inr ⟨y, hys, hpy⟩

private lemma lcmInterval_ne_of_prime_in_Ioc {m n k p : ℕ}
    (hp : p.Prime) (hmem : p ∈ Finset.Ioc m (m + k)) (hnm : n + k ≤ m) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hpm : p ∣ Finset.lcmInterval m k := by
    unfold Finset.lcmInterval
    exact Finset.dvd_lcm hmem
  rw [heq] at hpm
  unfold Finset.lcmInterval at hpm
  have ⟨y, hy, hpy⟩ := (prime_dvd_finset_lcm_iff hp (Finset.Ioc n (n + k))).mp hpm
  rw [Finset.mem_Ioc] at hmem hy
  have hle : p ≤ y := Nat.le_of_dvd (by omega) hpy
  omega

private abbrev StripClosed (lo hi : ℕ) : Prop :=
  ∀ {m n k : ℕ}, lo ≤ m → m < hi → m ≤ 4 * k ^ 2 → n + k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

private abbrev S := StripClosed

private lemma close_chunk {lo hi : ℕ} (d0 count : ℕ)
    (h : (runAuto d0 count lo == hi) = true) :
    StripClosed lo hi := by
  have hlast : runAuto d0 count lo = hi := beq_iff_eq.mp h
  intro m n k hlo hhi hm4k2 hnm
  obtain ⟨x, d, hstep, hxm, hmxd⟩ := runAuto_sound d0 count lo hi hlast m hlo hhi
  unfold deltaStep at hstep
  have hs12 := bool_and_mp hstep
  have hs1 := bool_and_mp hs12.1
  have hy_prime : (x + d).Prime := fast_prime_ge_65537_sound hs1.1
  have hd_pos : 0 < d := of_decide_eq_true hs1.2
  have hquad : 4 * (d - 1) ^ 2 < x := of_decide_eq_true hs12.2
  have hlt_sq : (d - 1) ^ 2 < k ^ 2 := by omega
  have hlt_k : d - 1 < k := by nlinarith
  have hy_le : x + d ≤ m + k := by omega
  exact lcmInterval_ne_of_prime_in_Ioc hy_prime (by rw [Finset.mem_Ioc]; exact ⟨hmxd, hy_le⟩) hnm

private lemma k {lo hi : ℕ} (d0 : ℕ)
    (h : (runAuto d0 80 lo == hi) = true) :
    S lo hi :=
  close_chunk d0 80 h

private lemma mrg {a b c : ℕ} (h1 : S a b) (h2 : S b c) : S a c := by
  intro m n k ha hc hm4k2 hnm
  by_cases hb : m < b
  · exact h1 ha hb hm4k2 hnm
  · exact h2 (by omega) hc hm4k2 hnm

private lemma m8 {a b c d e f g h i : ℕ}
    (h1 : S a b) (h2 : S b c) (h3 : S c d) (h4 : S d e)
    (h5 : S e f) (h6 : S f g) (h7 : S g h) (h8 : S h i) : S a i :=
  mrg (mrg (mrg h1 h2) (mrg h3 h4)) (mrg (mrg h5 h6) (mrg h7 h8))

-- =============================================================================
-- SECTION 3: QUADRATIC STRIP CHUNKS [1073741823, 4294978873) (1640 CHUNKS)
-- =============================================================================

private lemma c680 : S 2146674259 2148526109 := k 23166 (by decide +kernel)
private lemma c681 : S 2148526109 2150378899 := k 23176 (by decide +kernel)
private lemma c682 : S 2150378899 2152232293 := k 23186 (by decide +kernel)
private lemma c683 : S 2152232293 2154086477 := k 23196 (by decide +kernel)
private lemma c684 : S 2154086477 2155941211 := k 23206 (by decide +kernel)
private lemma c685 : S 2155941211 2157797101 := k 23216 (by decide +kernel)
private lemma c686 : S 2157797101 2159653763 := k 23226 (by decide +kernel)
private lemma c687 : S 2159653763 2161511167 := k 23236 (by decide +kernel)
private lemma c688 : S 2161511167 2163369433 := k 23246 (by decide +kernel)
private lemma c689 : S 2163369433 2165228633 := k 23256 (by decide +kernel)
private lemma c690 : S 2165228633 2167088291 := k 23266 (by decide +kernel)
private lemma c691 : S 2167088291 2168949071 := k 23276 (by decide +kernel)
private lemma c692 : S 2168949071 2170810687 := k 23286 (by decide +kernel)
private lemma c693 : S 2170810687 2172673187 := k 23296 (by decide +kernel)
private lemma c694 : S 2172673187 2174536153 := k 23306 (by decide +kernel)
private lemma c695 : S 2174536153 2176400069 := k 23316 (by decide +kernel)
private lemma c696 : S 2176400069 2178264871 := k 23326 (by decide +kernel)
private lemma c697 : S 2178264871 2180130437 := k 23336 (by decide +kernel)
private lemma c698 : S 2180130437 2181996647 := k 23346 (by decide +kernel)
private lemma c699 : S 2181996647 2183863733 := k 23356 (by decide +kernel)
private lemma c700 : S 2183863733 2185731781 := k 23366 (by decide +kernel)
private lemma c701 : S 2185731781 2187600479 := k 23376 (by decide +kernel)
private lemma c702 : S 2187600479 2189469871 := k 23386 (by decide +kernel)
private lemma c703 : S 2189469871 2191340227 := k 23396 (by decide +kernel)
private lemma c704 : S 2191340227 2193211213 := k 23406 (by decide +kernel)
private lemma c705 : S 2193211213 2195083229 := k 23416 (by decide +kernel)
private lemma c706 : S 2195083229 2196955711 := k 23426 (by decide +kernel)
private lemma c707 : S 2196955711 2198829343 := k 23436 (by decide +kernel)
private lemma c708 : S 2198829343 2200703213 := k 23446 (by decide +kernel)
private lemma c709 : S 2200703213 2202578153 := k 23456 (by decide +kernel)
private lemma c710 : S 2202578153 2204454017 := k 23466 (by decide +kernel)
private lemma c711 : S 2204454017 2206330493 := k 23476 (by decide +kernel)
private lemma c712 : S 2206330493 2208208153 := k 23486 (by decide +kernel)
private lemma c713 : S 2208208153 2210086313 := k 23496 (by decide +kernel)
private lemma c714 : S 2210086313 2211965243 := k 23506 (by decide +kernel)
private lemma c715 : S 2211965243 2213845091 := k 23516 (by decide +kernel)
private lemma c716 : S 2213845091 2215725737 := k 23526 (by decide +kernel)
private lemma c717 : S 2215725737 2217607433 := k 23536 (by decide +kernel)
private lemma c718 : S 2217607433 2219489711 := k 23546 (by decide +kernel)
private lemma c719 : S 2219489711 2221372817 := k 23556 (by decide +kernel)
private lemma c720 : S 2221372817 2223256663 := k 23566 (by decide +kernel)
private lemma c721 : S 2223256663 2225141383 := k 23576 (by decide +kernel)
private lemma c722 : S 2225141383 2227026463 := k 23586 (by decide +kernel)
private lemma c723 : S 2227026463 2228912579 := k 23596 (by decide +kernel)
private lemma c724 : S 2228912579 2230799797 := k 23606 (by decide +kernel)
private lemma c725 : S 2230799797 2232687727 := k 23616 (by decide +kernel)
private lemma c726 : S 2232687727 2234576213 := k 23626 (by decide +kernel)
private lemma c727 : S 2234576213 2236465783 := k 23636 (by decide +kernel)
private lemma c728 : S 2236465783 2238356053 := k 23646 (by decide +kernel)
private lemma c729 : S 2238356053 2240246923 := k 23656 (by decide +kernel)
private lemma c730 : S 2240246923 2242138897 := k 23666 (by decide +kernel)
private lemma c731 : S 2242138897 2244031351 := k 23676 (by decide +kernel)
private lemma c732 : S 2244031351 2245924957 := k 23686 (by decide +kernel)
private lemma c733 : S 2245924957 2247819569 := k 23696 (by decide +kernel)
private lemma c734 : S 2247819569 2249714743 := k 23706 (by decide +kernel)
private lemma c735 : S 2249714743 2251610689 := k 23716 (by decide +kernel)
private lemma c736 : S 2251610689 2253507287 := k 23726 (by decide +kernel)
private lemma c737 : S 2253507287 2255404777 := k 23736 (by decide +kernel)
private lemma c738 : S 2255404777 2257302661 := k 23746 (by decide +kernel)
private lemma c739 : S 2257302661 2259201871 := k 23756 (by decide +kernel)
private lemma c740 : S 2259201871 2261101747 := k 23766 (by decide +kernel)
private lemma c741 : S 2261101747 2263002451 := k 23776 (by decide +kernel)
private lemma c742 : S 2263002451 2264903969 := k 23786 (by decide +kernel)
private lemma c743 : S 2264903969 2266806683 := k 23796 (by decide +kernel)
private lemma c744 : S 2266806683 2268709613 := k 23806 (by decide +kernel)
private lemma c745 : S 2268709613 2270613419 := k 23816 (by decide +kernel)
private lemma c746 : S 2270613419 2272518179 := k 23826 (by decide +kernel)
private lemma c747 : S 2272518179 2274423383 := k 23836 (by decide +kernel)
private lemma c748 : S 2274423383 2276329687 := k 23846 (by decide +kernel)
private lemma c749 : S 2276329687 2278236713 := k 23856 (by decide +kernel)
private lemma c750 : S 2278236713 2280144599 := k 23866 (by decide +kernel)
private lemma c751 : S 2280144599 2282053057 := k 23876 (by decide +kernel)
private lemma c752 : S 2282053057 2283962299 := k 23886 (by decide +kernel)
private lemma c753 : S 2283962299 2285872499 := k 23896 (by decide +kernel)
private lemma c754 : S 2285872499 2287783363 := k 23906 (by decide +kernel)
private lemma c755 : S 2287783363 2289695341 := k 23916 (by decide +kernel)
private lemma c756 : S 2289695341 2291607863 := k 23926 (by decide +kernel)
private lemma c757 : S 2291607863 2293521193 := k 23936 (by decide +kernel)
private lemma c758 : S 2293521193 2295435511 := k 23946 (by decide +kernel)
private lemma c759 : S 2295435511 2297350729 := k 23956 (by decide +kernel)
private lemma c760 : S 2297350729 2299266341 := k 23966 (by decide +kernel)
private lemma c761 : S 2299266341 2301182813 := k 23976 (by decide +kernel)
private lemma c762 : S 2301182813 2303100427 := k 23986 (by decide +kernel)
private lemma c763 : S 2303100427 2305018411 := k 23996 (by decide +kernel)
private lemma c764 : S 2305018411 2306937473 := k 24006 (by decide +kernel)
private lemma c765 : S 2306937473 2308857059 := k 24016 (by decide +kernel)
private lemma c766 : S 2308857059 2310777617 := k 24026 (by decide +kernel)
private lemma c767 : S 2310777617 2312699173 := k 24036 (by decide +kernel)
private lemma c768 : S 2312699173 2314621357 := k 24046 (by decide +kernel)
private lemma c769 : S 2314621357 2316544523 := k 24056 (by decide +kernel)
private lemma c770 : S 2316544523 2318468437 := k 24066 (by decide +kernel)
private lemma c771 : S 2318468437 2320393043 := k 24076 (by decide +kernel)
private lemma c772 : S 2320393043 2322318389 := k 24086 (by decide +kernel)
private lemma c773 : S 2322318389 2324244841 := k 24096 (by decide +kernel)
private lemma c774 : S 2324244841 2326171951 := k 24106 (by decide +kernel)
private lemma c775 : S 2326171951 2328099881 := k 24116 (by decide +kernel)
private lemma c776 : S 2328099881 2330028557 := k 24126 (by decide +kernel)
private lemma c777 : S 2330028557 2331957869 := k 24136 (by decide +kernel)
private lemma c778 : S 2331957869 2333888147 := k 24146 (by decide +kernel)
private lemma c779 : S 2333888147 2335819133 := k 24156 (by decide +kernel)
private lemma c780 : S 2335819133 2337751037 := k 24166 (by decide +kernel)
private lemma c781 : S 2337751037 2339683783 := k 24176 (by decide +kernel)
private lemma c782 : S 2339683783 2341617449 := k 24186 (by decide +kernel)
private lemma c783 : S 2341617449 2343551633 := k 24196 (by decide +kernel)
private lemma c784 : S 2343551633 2345486183 := k 24206 (by decide +kernel)
private lemma c785 : S 2345486183 2347421927 := k 24216 (by decide +kernel)
private lemma c786 : S 2347421927 2349358691 := k 24226 (by decide +kernel)
private lemma c787 : S 2349358691 2351296093 := k 24236 (by decide +kernel)
private lemma c788 : S 2351296093 2353234439 := k 24246 (by decide +kernel)
private lemma c789 : S 2353234439 2355173507 := k 24256 (by decide +kernel)
private lemma c790 : S 2355173507 2357112881 := k 24266 (by decide +kernel)
private lemma c791 : S 2357112881 2359053611 := k 24276 (by decide +kernel)
private lemma c792 : S 2359053611 2360994787 := k 24286 (by decide +kernel)
private lemma c793 : S 2360994787 2362937167 := k 24296 (by decide +kernel)
private lemma c794 : S 2362937167 2364879841 := k 24306 (by decide +kernel)
private lemma c795 : S 2364879841 2366823611 := k 24316 (by decide +kernel)
private lemma c796 : S 2366823611 2368768211 := k 24326 (by decide +kernel)
private lemma c797 : S 2368768211 2370713399 := k 24334 (by decide +kernel)
private lemma c798 : S 2370713399 2372659643 := k 24344 (by decide +kernel)
private lemma c799 : S 2372659643 2374606489 := k 24354 (by decide +kernel)
private lemma c800 : S 2374606489 2376554203 := k 24364 (by decide +kernel)
private lemma c801 : S 2376554203 2378502323 := k 24374 (by decide +kernel)
private lemma c802 : S 2378502323 2380451641 := k 24384 (by decide +kernel)
private lemma c803 : S 2380451641 2382401711 := k 24394 (by decide +kernel)
private lemma c804 : S 2382401711 2384352571 := k 24404 (by decide +kernel)
private lemma c805 : S 2384352571 2386304293 := k 24414 (by decide +kernel)
private lemma c806 : S 2386304293 2388256417 := k 24424 (by decide +kernel)
private lemma c807 : S 2388256417 2390209849 := k 24434 (by decide +kernel)
private lemma c808 : S 2390209849 2392163971 := k 24444 (by decide +kernel)
private lemma c809 : S 2392163971 2394118841 := k 24454 (by decide +kernel)
private lemma c810 : S 2394118841 2396074411 := k 24464 (by decide +kernel)
private lemma c811 : S 2396074411 2398030787 := k 24474 (by decide +kernel)
private lemma c812 : S 2398030787 2399988233 := k 24484 (by decide +kernel)
private lemma c813 : S 2399988233 2401946341 := k 24494 (by decide +kernel)
private lemma c814 : S 2401946341 2403905393 := k 24504 (by decide +kernel)
private lemma c815 : S 2403905393 2405865103 := k 24514 (by decide +kernel)
private lemma c816 : S 2405865103 2407825289 := k 24524 (by decide +kernel)
private lemma c817 : S 2407825289 2409786469 := k 24534 (by decide +kernel)
private lemma c818 : S 2409786469 2411748631 := k 24544 (by decide +kernel)
private lemma c819 : S 2411748631 2413711627 := k 24554 (by decide +kernel)
private lemma c820 : S 2413711627 2415675623 := k 24564 (by decide +kernel)
private lemma c821 : S 2415675623 2417640089 := k 24574 (by decide +kernel)
private lemma c822 : S 2417640089 2419605541 := k 24584 (by decide +kernel)
private lemma c823 : S 2419605541 2421571739 := k 24594 (by decide +kernel)
private lemma c824 : S 2421571739 2423538463 := k 24604 (by decide +kernel)
private lemma c825 : S 2423538463 2425506023 := k 24614 (by decide +kernel)
private lemma c826 : S 2425506023 2427474223 := k 24624 (by decide +kernel)
private lemma c827 : S 2427474223 2429443519 := k 24634 (by decide +kernel)
private lemma c828 : S 2429443519 2431413511 := k 24644 (by decide +kernel)
private lemma c829 : S 2431413511 2433384293 := k 24654 (by decide +kernel)
private lemma c830 : S 2433384293 2435355941 := k 24664 (by decide +kernel)
private lemma c831 : S 2435355941 2437328429 := k 24674 (by decide +kernel)
private lemma c832 : S 2437328429 2439301651 := k 24684 (by decide +kernel)
private lemma c833 : S 2439301651 2441275469 := k 24694 (by decide +kernel)
private lemma c834 : S 2441275469 2443250483 := k 24704 (by decide +kernel)
private lemma c835 : S 2443250483 2445225929 := k 24714 (by decide +kernel)
private lemma c836 : S 2445225929 2447202631 := k 24724 (by decide +kernel)
private lemma c837 : S 2447202631 2449179721 := k 24734 (by decide +kernel)
private lemma c838 : S 2449179721 2451157927 := k 24744 (by decide +kernel)
private lemma c839 : S 2451157927 2453137121 := k 24754 (by decide +kernel)
private lemma c840 : S 2453137121 2455116767 := k 24764 (by decide +kernel)
private lemma c841 : S 2455116767 2457097189 := k 24774 (by decide +kernel)
private lemma c842 : S 2457097189 2459078389 := k 24784 (by decide +kernel)
private lemma c843 : S 2459078389 2461060391 := k 24794 (by decide +kernel)
private lemma c844 : S 2461060391 2463043309 := k 24804 (by decide +kernel)
private lemma c845 : S 2463043309 2465026943 := k 24814 (by decide +kernel)
private lemma c846 : S 2465026943 2467011383 := k 24824 (by decide +kernel)
private lemma c847 : S 2467011383 2468996869 := k 24834 (by decide +kernel)
private lemma c848 : S 2468996869 2470982687 := k 24844 (by decide +kernel)
private lemma c849 : S 2470982687 2472969847 := k 24854 (by decide +kernel)
private lemma c850 : S 2472969847 2474957213 := k 24864 (by decide +kernel)
private lemma c851 : S 2474957213 2476945333 := k 24874 (by decide +kernel)
private lemma c852 : S 2476945333 2478934517 := k 24884 (by decide +kernel)
private lemma c853 : S 2478934517 2480924659 := k 24894 (by decide +kernel)
private lemma c854 : S 2480924659 2482915367 := k 24904 (by decide +kernel)
private lemma c855 : S 2482915367 2484906841 := k 24914 (by decide +kernel)
private lemma c856 : S 2484906841 2486899279 := k 24924 (by decide +kernel)
private lemma c857 : S 2486899279 2488892389 := k 24934 (by decide +kernel)
private lemma c858 : S 2488892389 2490886609 := k 24944 (by decide +kernel)
private lemma c859 : S 2490886609 2492881711 := k 24954 (by decide +kernel)
private lemma c860 : S 2492881711 2494877317 := k 24964 (by decide +kernel)
private lemma c861 : S 2494877317 2496873727 := k 24974 (by decide +kernel)
private lemma c862 : S 2496873727 2498870921 := k 24984 (by decide +kernel)
private lemma c863 : S 2498870921 2500868987 := k 24994 (by decide +kernel)
private lemma c864 : S 2500868987 2502867617 := k 25004 (by decide +kernel)
private lemma c865 : S 2502867617 2504867317 := k 25014 (by decide +kernel)
private lemma c866 : S 2504867317 2506867679 := k 25024 (by decide +kernel)
private lemma c867 : S 2506867679 2508868981 := k 25034 (by decide +kernel)
private lemma c868 : S 2508868981 2510871001 := k 25044 (by decide +kernel)
private lemma c869 : S 2510871001 2512873697 := k 25054 (by decide +kernel)
private lemma c870 : S 2512873697 2514877399 := k 25064 (by decide +kernel)
private lemma c871 : S 2514877399 2516881799 := k 25074 (by decide +kernel)
private lemma c872 : S 2516881799 2518887097 := k 25084 (by decide +kernel)
private lemma c873 : S 2518887097 2520893423 := k 25094 (by decide +kernel)
private lemma c874 : S 2520893423 2522900371 := k 25104 (by decide +kernel)
private lemma c875 : S 2522900371 2524908163 := k 25114 (by decide +kernel)
private lemma c876 : S 2524908163 2526916829 := k 25124 (by decide +kernel)
private lemma c877 : S 2526916829 2528926181 := k 25134 (by decide +kernel)
private lemma c878 : S 2528926181 2530936159 := k 25144 (by decide +kernel)
private lemma c879 : S 2530936159 2532946883 := k 25154 (by decide +kernel)
private lemma c880 : S 2532946883 2534958367 := k 25164 (by decide +kernel)
private lemma c881 : S 2534958367 2536970671 := k 25174 (by decide +kernel)
private lemma c882 : S 2536970671 2538983957 := k 25184 (by decide +kernel)
private lemma c883 : S 2538983957 2540998073 := k 25194 (by decide +kernel)
private lemma c884 : S 2540998073 2543012947 := k 25204 (by decide +kernel)
private lemma c885 : S 2543012947 2545028851 := k 25214 (by decide +kernel)
private lemma c886 : S 2545028851 2547045311 := k 25224 (by decide +kernel)
private lemma c887 : S 2547045311 2549062961 := k 25234 (by decide +kernel)
private lemma c888 : S 2549062961 2551081139 := k 25244 (by decide +kernel)
private lemma c889 : S 2551081139 2553100031 := k 25254 (by decide +kernel)
private lemma c890 : S 2553100031 2555119621 := k 25264 (by decide +kernel)
private lemma c891 : S 2555119621 2557140497 := k 25274 (by decide +kernel)
private lemma c892 : S 2557140497 2559161977 := k 25284 (by decide +kernel)
private lemma c893 : S 2559161977 2561184299 := k 25294 (by decide +kernel)
private lemma c894 : S 2561184299 2563207109 := k 25304 (by decide +kernel)
private lemma c895 : S 2563207109 2565230839 := k 25314 (by decide +kernel)
private lemma c896 : S 2565230839 2567255293 := k 25324 (by decide +kernel)
private lemma c897 : S 2567255293 2569280459 := k 25334 (by decide +kernel)
private lemma c898 : S 2569280459 2571306737 := k 25344 (by decide +kernel)
private lemma c899 : S 2571306737 2573333573 := k 25354 (by decide +kernel)
private lemma c900 : S 2573333573 2575361207 := k 25364 (by decide +kernel)
private lemma c901 : S 2575361207 2577389603 := k 25374 (by decide +kernel)
private lemma c902 : S 2577389603 2579418679 := k 25384 (by decide +kernel)
private lemma c903 : S 2579418679 2581448503 := k 25394 (by decide +kernel)
private lemma c904 : S 2581448503 2583479387 := k 25404 (by decide +kernel)
private lemma c905 : S 2583479387 2585511151 := k 25414 (by decide +kernel)
private lemma c906 : S 2585511151 2587543537 := k 25424 (by decide +kernel)
private lemma c907 : S 2587543537 2589576793 := k 25434 (by decide +kernel)
private lemma c908 : S 2589576793 2591610701 := k 25444 (by decide +kernel)
private lemma c909 : S 2591610701 2593645513 := k 25454 (by decide +kernel)
private lemma c910 : S 2593645513 2595680881 := k 25464 (by decide +kernel)
private lemma c911 : S 2595680881 2597717203 := k 25474 (by decide +kernel)
private lemma c912 : S 2597717203 2599754683 := k 25484 (by decide +kernel)
private lemma c913 : S 2599754683 2601792943 := k 25494 (by decide +kernel)
private lemma c914 : S 2601792943 2603831861 := k 25504 (by decide +kernel)
private lemma c915 : S 2603831861 2605871381 := k 25514 (by decide +kernel)
private lemma c916 : S 2605871381 2607912067 := k 25524 (by decide +kernel)
private lemma c917 : S 2607912067 2609953279 := k 25534 (by decide +kernel)
private lemma c918 : S 2609953279 2611995409 := k 25544 (by decide +kernel)
private lemma c919 : S 2611995409 2614038341 := k 25554 (by decide +kernel)
private lemma c920 : S 2614038341 2616082081 := k 25564 (by decide +kernel)
private lemma c921 : S 2616082081 2618126419 := k 25574 (by decide +kernel)
private lemma c922 : S 2618126419 2620172021 := k 25584 (by decide +kernel)
private lemma c923 : S 2620172021 2622218047 := k 25594 (by decide +kernel)
private lemma c924 : S 2622218047 2624264837 := k 25604 (by decide +kernel)
private lemma c925 : S 2624264837 2626312853 := k 25614 (by decide +kernel)
private lemma c926 : S 2626312853 2628361289 := k 25624 (by decide +kernel)
private lemma c927 : S 2628361289 2630410649 := k 25634 (by decide +kernel)
private lemma c928 : S 2630410649 2632460503 := k 25644 (by decide +kernel)
private lemma c929 : S 2632460503 2634511091 := k 25654 (by decide +kernel)
private lemma c930 : S 2634511091 2636562899 := k 25664 (by decide +kernel)
private lemma c931 : S 2636562899 2638615487 := k 25674 (by decide +kernel)
private lemma c932 : S 2638615487 2640668551 := k 25684 (by decide +kernel)
private lemma c933 : S 2640668551 2642722477 := k 25694 (by decide +kernel)
private lemma c934 : S 2642722477 2644777627 := k 25704 (by decide +kernel)
private lemma c935 : S 2644777627 2646833159 := k 25714 (by decide +kernel)
private lemma c936 : S 2646833159 2648889791 := k 25724 (by decide +kernel)
private lemma c937 : S 2648889791 2650946983 := k 25734 (by decide +kernel)
private lemma c938 : S 2650946983 2653005083 := k 25744 (by decide +kernel)
private lemma c939 : S 2653005083 2655063977 := k 25754 (by decide +kernel)
private lemma c940 : S 2655063977 2657123797 := k 25764 (by decide +kernel)
private lemma c941 : S 2657123797 2659184153 := k 25774 (by decide +kernel)
private lemma c942 : S 2659184153 2661245513 := k 25784 (by decide +kernel)
private lemma c943 : S 2661245513 2663307953 := k 25794 (by decide +kernel)
private lemma c944 : S 2663307953 2665370849 := k 25804 (by decide +kernel)
private lemma c945 : S 2665370849 2667434743 := k 25814 (by decide +kernel)
private lemma c946 : S 2667434743 2669499293 := k 25824 (by decide +kernel)
private lemma c947 : S 2669499293 2671564561 := k 25834 (by decide +kernel)
private lemma c948 : S 2671564561 2673630571 := k 25844 (by decide +kernel)
private lemma c949 : S 2673630571 2675697529 := k 25854 (by decide +kernel)
private lemma c950 : S 2675697529 2677765381 := k 25864 (by decide +kernel)
private lemma c951 : S 2677765381 2679833851 := k 25874 (by decide +kernel)
private lemma c952 : S 2679833851 2681903009 := k 25884 (by decide +kernel)
private lemma c953 : S 2681903009 2683973179 := k 25894 (by decide +kernel)
private lemma c954 : S 2683973179 2686044233 := k 25904 (by decide +kernel)
private lemma c955 : S 2686044233 2688115627 := k 25914 (by decide +kernel)
private lemma c956 : S 2688115627 2690188037 := k 25924 (by decide +kernel)
private lemma c957 : S 2690188037 2692261211 := k 25934 (by decide +kernel)
private lemma c958 : S 2692261211 2694335183 := k 25944 (by decide +kernel)
private lemma c959 : S 2694335183 2696409973 := k 25954 (by decide +kernel)
private lemma c960 : S 2696409973 2698485623 := k 25964 (by decide +kernel)
private lemma c961 : S 2698485623 2700562127 := k 25974 (by decide +kernel)
private lemma c962 : S 2700562127 2702639321 := k 25984 (by decide +kernel)
private lemma c963 : S 2702639321 2704717429 := k 25994 (by decide +kernel)
private lemma c964 : S 2704717429 2706796399 := k 26004 (by decide +kernel)
private lemma c965 : S 2706796399 2708876321 := k 26014 (by decide +kernel)
private lemma c966 : S 2708876321 2710956739 := k 26024 (by decide +kernel)
private lemma c967 : S 2710956739 2713037707 := k 26034 (by decide +kernel)
private lemma c968 : S 2713037707 2715119731 := k 26044 (by decide +kernel)
private lemma c969 : S 2715119731 2717202511 := k 26054 (by decide +kernel)
private lemma c970 : S 2717202511 2719286147 := k 26064 (by decide +kernel)
private lemma c971 : S 2719286147 2721370679 := k 26074 (by decide +kernel)
private lemma c972 : S 2721370679 2723455897 := k 26084 (by decide +kernel)
private lemma c973 : S 2723455897 2725542073 := k 26094 (by decide +kernel)
private lemma c974 : S 2725542073 2727628931 := k 26104 (by decide +kernel)
private lemma c975 : S 2727628931 2729716417 := k 26114 (by decide +kernel)
private lemma c976 : S 2729716417 2731804903 := k 26124 (by decide +kernel)
private lemma c977 : S 2731804903 2733894013 := k 26134 (by decide +kernel)
private lemma c978 : S 2733894013 2735984023 := k 26144 (by decide +kernel)
private lemma c979 : S 2735984023 2738074697 := k 26154 (by decide +kernel)
private lemma c980 : S 2738074697 2740166213 := k 26164 (by decide +kernel)
private lemma c981 : S 2740166213 2742258709 := k 26174 (by decide +kernel)
private lemma c982 : S 2742258709 2744352223 := k 26184 (by decide +kernel)
private lemma c983 : S 2744352223 2746446011 := k 26194 (by decide +kernel)
private lemma c984 : S 2746446011 2748541063 := k 26204 (by decide +kernel)
private lemma c985 : S 2748541063 2750637083 := k 26214 (by decide +kernel)
private lemma c986 : S 2750637083 2752733603 := k 26224 (by decide +kernel)
private lemma c987 : S 2752733603 2754830999 := k 26234 (by decide +kernel)
private lemma c988 : S 2754830999 2756929177 := k 26244 (by decide +kernel)
private lemma c989 : S 2756929177 2759027989 := k 26254 (by decide +kernel)
private lemma c990 : S 2759027989 2761127543 := k 26264 (by decide +kernel)
private lemma c991 : S 2761127543 2763227689 := k 26274 (by decide +kernel)
private lemma c992 : S 2763227689 2765329033 := k 26284 (by decide +kernel)
private lemma c993 : S 2765329033 2767430891 := k 26294 (by decide +kernel)
private lemma c994 : S 2767430891 2769533743 := k 26304 (by decide +kernel)
private lemma c995 : S 2769533743 2771637461 := k 26314 (by decide +kernel)
private lemma c996 : S 2771637461 2773742003 := k 26324 (by decide +kernel)
private lemma c997 : S 2773742003 2775847469 := k 26334 (by decide +kernel)
private lemma c998 : S 2775847469 2777953657 := k 26344 (by decide +kernel)
private lemma c999 : S 2777953657 2780060747 := k 26354 (by decide +kernel)
private lemma c1000 : S 2780060747 2782168513 := k 26364 (by decide +kernel)
private lemma c1001 : S 2782168513 2784276877 := k 26374 (by decide +kernel)
private lemma c1002 : S 2784276877 2786385971 := k 26384 (by decide +kernel)
private lemma c1003 : S 2786385971 2788496033 := k 26394 (by decide +kernel)
private lemma c1004 : S 2788496033 2790606853 := k 26404 (by decide +kernel)
private lemma c1005 : S 2790606853 2792718517 := k 26414 (by decide +kernel)
private lemma c1006 : S 2792718517 2794830803 := k 26424 (by decide +kernel)
private lemma c1007 : S 2794830803 2796943951 := k 26434 (by decide +kernel)
private lemma c1008 : S 2796943951 2799057869 := k 26444 (by decide +kernel)
private lemma c1009 : S 2799057869 2801172883 := k 26454 (by decide +kernel)
private lemma c1010 : S 2801172883 2803288309 := k 26464 (by decide +kernel)
private lemma c1011 : S 2803288309 2805404881 := k 26474 (by decide +kernel)
private lemma c1012 : S 2805404881 2807522189 := k 26484 (by decide +kernel)
private lemma c1013 : S 2807522189 2809640287 := k 26494 (by decide +kernel)
private lemma c1014 : S 2809640287 2811758953 := k 26504 (by decide +kernel)
private lemma c1015 : S 2811758953 2813878637 := k 26514 (by decide +kernel)
private lemma c1016 : S 2813878637 2815999279 := k 26524 (by decide +kernel)
private lemma c1017 : S 2815999279 2818120343 := k 26532 (by decide +kernel)
private lemma c1018 : S 2818120343 2820242011 := k 26542 (by decide +kernel)
private lemma c1019 : S 2820242011 2822364817 := k 26552 (by decide +kernel)
private lemma c1020 : S 2822364817 2824488229 := k 26562 (by decide +kernel)
private lemma c1021 : S 2824488229 2826612527 := k 26572 (by decide +kernel)
private lemma c1022 : S 2826612527 2828737711 := k 26582 (by decide +kernel)
private lemma c1023 : S 2828737711 2830863527 := k 26592 (by decide +kernel)
private lemma c1024 : S 2830863527 2832990689 := k 26602 (by decide +kernel)
private lemma c1025 : S 2832990689 2835117997 := k 26612 (by decide +kernel)
private lemma c1026 : S 2835117997 2837246011 := k 26622 (by decide +kernel)
private lemma c1027 : S 2837246011 2839375237 := k 26632 (by decide +kernel)
private lemma c1028 : S 2839375237 2841505297 := k 26642 (by decide +kernel)
private lemma c1029 : S 2841505297 2843635819 := k 26652 (by decide +kernel)
private lemma c1030 : S 2843635819 2845767227 := k 26662 (by decide +kernel)
private lemma c1031 : S 2845767227 2847899779 := k 26672 (by decide +kernel)
private lemma c1032 : S 2847899779 2850032491 := k 26682 (by decide +kernel)
private lemma c1033 : S 2850032491 2852166193 := k 26692 (by decide +kernel)
private lemma c1034 : S 2852166193 2854300991 := k 26702 (by decide +kernel)
private lemma c1035 : S 2854300991 2856436391 := k 26712 (by decide +kernel)
private lemma c1036 : S 2856436391 2858572531 := k 26722 (by decide +kernel)
private lemma c1037 : S 2858572531 2860709827 := k 26732 (by decide +kernel)
private lemma c1038 : S 2860709827 2862847993 := k 26742 (by decide +kernel)
private lemma c1039 : S 2862847993 2864986609 := k 26752 (by decide +kernel)
private lemma c1040 : S 2864986609 2867126371 := k 26762 (by decide +kernel)
private lemma c1041 : S 2867126371 2869266737 := k 26772 (by decide +kernel)
private lemma c1042 : S 2869266737 2871407969 := k 26782 (by decide +kernel)
private lemma c1043 : S 2871407969 2873549737 := k 26792 (by decide +kernel)
private lemma c1044 : S 2873549737 2875692593 := k 26802 (by decide +kernel)
private lemma c1045 : S 2875692593 2877836287 := k 26812 (by decide +kernel)
private lemma c1046 : S 2877836287 2879980307 := k 26822 (by decide +kernel)
private lemma c1047 : S 2879980307 2882125349 := k 26832 (by decide +kernel)
private lemma c1048 : S 2882125349 2884270997 := k 26842 (by decide +kernel)
private lemma c1049 : S 2884270997 2886417701 := k 26852 (by decide +kernel)
private lemma c1050 : S 2886417701 2888565457 := k 26862 (by decide +kernel)
private lemma c1051 : S 2888565457 2890713647 := k 26872 (by decide +kernel)
private lemma c1052 : S 2890713647 2892862751 := k 26882 (by decide +kernel)
private lemma c1053 : S 2892862751 2895012877 := k 26892 (by decide +kernel)
private lemma c1054 : S 2895012877 2897163193 := k 26902 (by decide +kernel)
private lemma c1055 : S 2897163193 2899314853 := k 26912 (by decide +kernel)
private lemma c1056 : S 2899314853 2901467123 := k 26922 (by decide +kernel)
private lemma c1057 : S 2901467123 2903620501 := k 26932 (by decide +kernel)
private lemma c1058 : S 2903620501 2905774723 := k 26942 (by decide +kernel)
private lemma c1059 : S 2905774723 2907929221 := k 26952 (by decide +kernel)
private lemma c1060 : S 2907929221 2910084439 := k 26962 (by decide +kernel)
private lemma c1061 : S 2910084439 2912240629 := k 26972 (by decide +kernel)
private lemma c1062 : S 2912240629 2914397777 := k 26982 (by decide +kernel)
private lemma c1063 : S 2914397777 2916555847 := k 26992 (by decide +kernel)
private lemma c1064 : S 2916555847 2918714459 := k 27002 (by decide +kernel)
private lemma c1065 : S 2918714459 2920874249 := k 27012 (by decide +kernel)
private lemma c1066 : S 2920874249 2923034339 := k 27022 (by decide +kernel)
private lemma c1067 : S 2923034339 2925195487 := k 27032 (by decide +kernel)
private lemma c1068 : S 2925195487 2927357219 := k 27042 (by decide +kernel)
private lemma c1069 : S 2927357219 2929520047 := k 27052 (by decide +kernel)
private lemma c1070 : S 2929520047 2931683597 := k 27062 (by decide +kernel)
private lemma c1071 : S 2931683597 2933847979 := k 27072 (by decide +kernel)
private lemma c1072 : S 2933847979 2936012819 := k 27082 (by decide +kernel)
private lemma c1073 : S 2936012819 2938178693 := k 27092 (by decide +kernel)
private lemma c1074 : S 2938178693 2940345349 := k 27102 (by decide +kernel)
private lemma c1075 : S 2940345349 2942512523 := k 27112 (by decide +kernel)
private lemma c1076 : S 2942512523 2944680649 := k 27122 (by decide +kernel)
private lemma c1077 : S 2944680649 2946849943 := k 27132 (by decide +kernel)
private lemma c1078 : S 2946849943 2949019949 := k 27142 (by decide +kernel)
private lemma c1079 : S 2949019949 2951190397 := k 27152 (by decide +kernel)
private lemma c1080 : S 2951190397 2953361791 := k 27162 (by decide +kernel)
private lemma c1081 : S 2953361791 2955533683 := k 27172 (by decide +kernel)
private lemma c1082 : S 2955533683 2957706641 := k 27182 (by decide +kernel)
private lemma c1083 : S 2957706641 2959880267 := k 27192 (by decide +kernel)
private lemma c1084 : S 2959880267 2962055093 := k 27202 (by decide +kernel)
private lemma c1085 : S 2962055093 2964230783 := k 27212 (by decide +kernel)
private lemma c1086 : S 2964230783 2966406743 := k 27222 (by decide +kernel)
private lemma c1087 : S 2966406743 2968583897 := k 27232 (by decide +kernel)
private lemma c1088 : S 2968583897 2970761881 := k 27242 (by decide +kernel)
private lemma c1089 : S 2970761881 2972940767 := k 27252 (by decide +kernel)
private lemma c1090 : S 2972940767 2975120483 := k 27262 (by decide +kernel)
private lemma c1091 : S 2975120483 2977300561 := k 27272 (by decide +kernel)
private lemma c1092 : S 2977300561 2979481553 := k 27282 (by decide +kernel)
private lemma c1093 : S 2979481553 2981663249 := k 27292 (by decide +kernel)
private lemma c1094 : S 2981663249 2983845983 := k 27302 (by decide +kernel)
private lemma c1095 : S 2983845983 2986029841 := k 27312 (by decide +kernel)
private lemma c1096 : S 2986029841 2988214169 := k 27322 (by decide +kernel)
private lemma c1097 : S 2988214169 2990399431 := k 27332 (by decide +kernel)
private lemma c1098 : S 2990399431 2992585553 := k 27342 (by decide +kernel)
private lemma c1099 : S 2992585553 2994772169 := k 27352 (by decide +kernel)
private lemma c1100 : S 2994772169 2996959619 := k 27362 (by decide +kernel)
private lemma c1101 : S 2996959619 2999147579 := k 27372 (by decide +kernel)
private lemma c1102 : S 2999147579 3001336483 := k 27382 (by decide +kernel)
private lemma c1103 : S 3001336483 3003526469 := k 27392 (by decide +kernel)
private lemma c1104 : S 3003526469 3005717161 := k 27402 (by decide +kernel)
private lemma c1105 : S 3005717161 3007908593 := k 27412 (by decide +kernel)
private lemma c1106 : S 3007908593 3010100941 := k 27422 (by decide +kernel)
private lemma c1107 : S 3010100941 3012294023 := k 27432 (by decide +kernel)
private lemma c1108 : S 3012294023 3014487823 := k 27442 (by decide +kernel)
private lemma c1109 : S 3014487823 3016682531 := k 27452 (by decide +kernel)
private lemma c1110 : S 3016682531 3018878371 := k 27462 (by decide +kernel)
private lemma c1111 : S 3018878371 3021074561 := k 27472 (by decide +kernel)
private lemma c1112 : S 3021074561 3023271491 := k 27482 (by decide +kernel)
private lemma c1113 : S 3023271491 3025469507 := k 27492 (by decide +kernel)
private lemma c1114 : S 3025469507 3027668239 := k 27502 (by decide +kernel)
private lemma c1115 : S 3027668239 3029867689 := k 27512 (by decide +kernel)
private lemma c1116 : S 3029867689 3032067733 := k 27522 (by decide +kernel)
private lemma c1117 : S 3032067733 3034268729 := k 27532 (by decide +kernel)
private lemma c1118 : S 3034268729 3036470377 := k 27542 (by decide +kernel)
private lemma c1119 : S 3036470377 3038673293 := k 27552 (by decide +kernel)
private lemma c1120 : S 3038673293 3040876903 := k 27562 (by decide +kernel)
private lemma c1121 : S 3040876903 3043081219 := k 27572 (by decide +kernel)
private lemma c1122 : S 3043081219 3045285979 := k 27582 (by decide +kernel)
private lemma c1123 : S 3045285979 3047492101 := k 27592 (by decide +kernel)
private lemma c1124 : S 3047492101 3049698937 := k 27602 (by decide +kernel)
private lemma c1125 : S 3049698937 3051906757 := k 27612 (by decide +kernel)
private lemma c1126 : S 3051906757 3054115091 := k 27622 (by decide +kernel)
private lemma c1127 : S 3054115091 3056324197 := k 27632 (by decide +kernel)
private lemma c1128 : S 3056324197 3058534211 := k 27642 (by decide +kernel)
private lemma c1129 : S 3058534211 3060744707 := k 27652 (by decide +kernel)
private lemma c1130 : S 3060744707 3062956289 := k 27662 (by decide +kernel)
private lemma c1131 : S 3062956289 3065168671 := k 27672 (by decide +kernel)
private lemma c1132 : S 3065168671 3067381601 := k 27682 (by decide +kernel)
private lemma c1133 : S 3067381601 3069595489 := k 27692 (by decide +kernel)
private lemma c1134 : S 3069595489 3071810197 := k 27702 (by decide +kernel)
private lemma c1135 : S 3071810197 3074025631 := k 27712 (by decide +kernel)
private lemma c1136 : S 3074025631 3076241809 := k 27722 (by decide +kernel)
private lemma c1137 : S 3076241809 3078459341 := k 27732 (by decide +kernel)
private lemma c1138 : S 3078459341 3080677441 := k 27742 (by decide +kernel)
private lemma c1139 : S 3080677441 3082896283 := k 27752 (by decide +kernel)
private lemma c1140 : S 3082896283 3085115639 := k 27762 (by decide +kernel)
private lemma c1141 : S 3085115639 3087335617 := k 27772 (by decide +kernel)
private lemma c1142 : S 3087335617 3089556929 := k 27782 (by decide +kernel)
private lemma c1143 : S 3089556929 3091778791 := k 27792 (by decide +kernel)
private lemma c1144 : S 3091778791 3094001291 := k 27802 (by decide +kernel)
private lemma c1145 : S 3094001291 3096224899 := k 27812 (by decide +kernel)
private lemma c1146 : S 3096224899 3098449493 := k 27822 (by decide +kernel)
private lemma c1147 : S 3098449493 3100674431 := k 27832 (by decide +kernel)
private lemma c1148 : S 3100674431 3102900421 := k 27842 (by decide +kernel)
private lemma c1149 : S 3102900421 3105126967 := k 27852 (by decide +kernel)
private lemma c1150 : S 3105126967 3107354477 := k 27862 (by decide +kernel)
private lemma c1151 : S 3107354477 3109582859 := k 27872 (by decide +kernel)
private lemma c1152 : S 3109582859 3111812051 := k 27882 (by decide +kernel)
private lemma c1153 : S 3111812051 3114042049 := k 27892 (by decide +kernel)
private lemma c1154 : S 3114042049 3116273063 := k 27902 (by decide +kernel)
private lemma c1155 : S 3116273063 3118504913 := k 27912 (by decide +kernel)
private lemma c1156 : S 3118504913 3120737051 := k 27922 (by decide +kernel)
private lemma c1157 : S 3120737051 3122970121 := k 27932 (by decide +kernel)
private lemma c1158 : S 3122970121 3125204087 := k 27942 (by decide +kernel)
private lemma c1159 : S 3125204087 3127438733 := k 27952 (by decide +kernel)

private lemma band : S 2146674259 3127438733 :=
  (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg c680 (mrg c681 c682)) (mrg (mrg c683 c684) (mrg c685 c686))) (mrg (mrg (mrg c687 c688) (mrg c689 c690)) (mrg (mrg c691 c692) (mrg c693 c694)))) (mrg (mrg (mrg c695 (mrg c696 c697)) (mrg (mrg c698 c699) (mrg c700 c701))) (mrg (mrg (mrg c702 c703) (mrg c704 c705)) (mrg (mrg c706 c707) (mrg c708 c709))))) (mrg (mrg (mrg (mrg c710 (mrg c711 c712)) (mrg (mrg c713 c714) (mrg c715 c716))) (mrg (mrg (mrg c717 c718) (mrg c719 c720)) (mrg (mrg c721 c722) (mrg c723 c724)))) (mrg (mrg (mrg c725 (mrg c726 c727)) (mrg (mrg c728 c729) (mrg c730 c731))) (mrg (mrg (mrg c732 c733) (mrg c734 c735)) (mrg (mrg c736 c737) (mrg c738 c739)))))) (mrg (mrg (mrg (mrg (mrg c740 (mrg c741 c742)) (mrg (mrg c743 c744) (mrg c745 c746))) (mrg (mrg (mrg c747 c748) (mrg c749 c750)) (mrg (mrg c751 c752) (mrg c753 c754)))) (mrg (mrg (mrg c755 (mrg c756 c757)) (mrg (mrg c758 c759) (mrg c760 c761))) (mrg (mrg (mrg c762 c763) (mrg c764 c765)) (mrg (mrg c766 c767) (mrg c768 c769))))) (mrg (mrg (mrg (mrg c770 (mrg c771 c772)) (mrg (mrg c773 c774) (mrg c775 c776))) (mrg (mrg (mrg c777 c778) (mrg c779 c780)) (mrg (mrg c781 c782) (mrg c783 c784)))) (mrg (mrg (mrg c785 (mrg c786 c787)) (mrg (mrg c788 c789) (mrg c790 c791))) (mrg (mrg (mrg c792 c793) (mrg c794 c795)) (mrg (mrg c796 c797) (mrg c798 c799))))))) (mrg (mrg (mrg (mrg (mrg (mrg c800 (mrg c801 c802)) (mrg (mrg c803 c804) (mrg c805 c806))) (mrg (mrg (mrg c807 c808) (mrg c809 c810)) (mrg (mrg c811 c812) (mrg c813 c814)))) (mrg (mrg (mrg c815 (mrg c816 c817)) (mrg (mrg c818 c819) (mrg c820 c821))) (mrg (mrg (mrg c822 c823) (mrg c824 c825)) (mrg (mrg c826 c827) (mrg c828 c829))))) (mrg (mrg (mrg (mrg c830 (mrg c831 c832)) (mrg (mrg c833 c834) (mrg c835 c836))) (mrg (mrg (mrg c837 c838) (mrg c839 c840)) (mrg (mrg c841 c842) (mrg c843 c844)))) (mrg (mrg (mrg c845 (mrg c846 c847)) (mrg (mrg c848 c849) (mrg c850 c851))) (mrg (mrg (mrg c852 c853) (mrg c854 c855)) (mrg (mrg c856 c857) (mrg c858 c859)))))) (mrg (mrg (mrg (mrg (mrg c860 (mrg c861 c862)) (mrg (mrg c863 c864) (mrg c865 c866))) (mrg (mrg (mrg c867 c868) (mrg c869 c870)) (mrg (mrg c871 c872) (mrg c873 c874)))) (mrg (mrg (mrg c875 (mrg c876 c877)) (mrg (mrg c878 c879) (mrg c880 c881))) (mrg (mrg (mrg c882 c883) (mrg c884 c885)) (mrg (mrg c886 c887) (mrg c888 c889))))) (mrg (mrg (mrg (mrg c890 (mrg c891 c892)) (mrg (mrg c893 c894) (mrg c895 c896))) (mrg (mrg (mrg c897 c898) (mrg c899 c900)) (mrg (mrg c901 c902) (mrg c903 c904)))) (mrg (mrg (mrg c905 (mrg c906 c907)) (mrg (mrg c908 c909) (mrg c910 c911))) (mrg (mrg (mrg c912 c913) (mrg c914 c915)) (mrg (mrg c916 c917) (mrg c918 c919)))))))) (mrg (mrg (mrg (mrg (mrg (mrg (mrg c920 (mrg c921 c922)) (mrg (mrg c923 c924) (mrg c925 c926))) (mrg (mrg (mrg c927 c928) (mrg c929 c930)) (mrg (mrg c931 c932) (mrg c933 c934)))) (mrg (mrg (mrg c935 (mrg c936 c937)) (mrg (mrg c938 c939) (mrg c940 c941))) (mrg (mrg (mrg c942 c943) (mrg c944 c945)) (mrg (mrg c946 c947) (mrg c948 c949))))) (mrg (mrg (mrg (mrg c950 (mrg c951 c952)) (mrg (mrg c953 c954) (mrg c955 c956))) (mrg (mrg (mrg c957 c958) (mrg c959 c960)) (mrg (mrg c961 c962) (mrg c963 c964)))) (mrg (mrg (mrg c965 (mrg c966 c967)) (mrg (mrg c968 c969) (mrg c970 c971))) (mrg (mrg (mrg c972 c973) (mrg c974 c975)) (mrg (mrg c976 c977) (mrg c978 c979)))))) (mrg (mrg (mrg (mrg (mrg c980 (mrg c981 c982)) (mrg (mrg c983 c984) (mrg c985 c986))) (mrg (mrg (mrg c987 c988) (mrg c989 c990)) (mrg (mrg c991 c992) (mrg c993 c994)))) (mrg (mrg (mrg c995 (mrg c996 c997)) (mrg (mrg c998 c999) (mrg c1000 c1001))) (mrg (mrg (mrg c1002 c1003) (mrg c1004 c1005)) (mrg (mrg c1006 c1007) (mrg c1008 c1009))))) (mrg (mrg (mrg (mrg c1010 (mrg c1011 c1012)) (mrg (mrg c1013 c1014) (mrg c1015 c1016))) (mrg (mrg (mrg c1017 c1018) (mrg c1019 c1020)) (mrg (mrg c1021 c1022) (mrg c1023 c1024)))) (mrg (mrg (mrg c1025 (mrg c1026 c1027)) (mrg (mrg c1028 c1029) (mrg c1030 c1031))) (mrg (mrg (mrg c1032 c1033) (mrg c1034 c1035)) (mrg (mrg c1036 c1037) (mrg c1038 c1039))))))) (mrg (mrg (mrg (mrg (mrg (mrg c1040 (mrg c1041 c1042)) (mrg (mrg c1043 c1044) (mrg c1045 c1046))) (mrg (mrg (mrg c1047 c1048) (mrg c1049 c1050)) (mrg (mrg c1051 c1052) (mrg c1053 c1054)))) (mrg (mrg (mrg c1055 (mrg c1056 c1057)) (mrg (mrg c1058 c1059) (mrg c1060 c1061))) (mrg (mrg (mrg c1062 c1063) (mrg c1064 c1065)) (mrg (mrg c1066 c1067) (mrg c1068 c1069))))) (mrg (mrg (mrg (mrg c1070 (mrg c1071 c1072)) (mrg (mrg c1073 c1074) (mrg c1075 c1076))) (mrg (mrg (mrg c1077 c1078) (mrg c1079 c1080)) (mrg (mrg c1081 c1082) (mrg c1083 c1084)))) (mrg (mrg (mrg c1085 (mrg c1086 c1087)) (mrg (mrg c1088 c1089) (mrg c1090 c1091))) (mrg (mrg (mrg c1092 c1093) (mrg c1094 c1095)) (mrg (mrg c1096 c1097) (mrg c1098 c1099)))))) (mrg (mrg (mrg (mrg (mrg c1100 (mrg c1101 c1102)) (mrg (mrg c1103 c1104) (mrg c1105 c1106))) (mrg (mrg (mrg c1107 c1108) (mrg c1109 c1110)) (mrg (mrg c1111 c1112) (mrg c1113 c1114)))) (mrg (mrg (mrg c1115 (mrg c1116 c1117)) (mrg (mrg c1118 c1119) (mrg c1120 c1121))) (mrg (mrg (mrg c1122 c1123) (mrg c1124 c1125)) (mrg (mrg c1126 c1127) (mrg c1128 c1129))))) (mrg (mrg (mrg (mrg c1130 (mrg c1131 c1132)) (mrg (mrg c1133 c1134) (mrg c1135 c1136))) (mrg (mrg (mrg c1137 c1138) (mrg c1139 c1140)) (mrg (mrg c1141 c1142) (mrg c1143 c1144)))) (mrg (mrg (mrg c1145 (mrg c1146 c1147)) (mrg (mrg c1148 c1149) (mrg c1150 c1151))) (mrg (mrg (mrg c1152 c1153) (mrg c1154 c1155)) (mrg (mrg c1156 c1157) (mrg c1158 c1159)))))))))

end Erdos677HighMFiniteBand2pow30To2pow32

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1.H1 := by
  intro k m n hk hmn hlo hstrip
  exact Erdos677HighMFiniteBand2pow30To2pow32.band (by omega) (by
    have := le_trans hstrip (min_le_right _ _)
    omega) (le_trans hstrip (min_le_left _ _)) hmn
