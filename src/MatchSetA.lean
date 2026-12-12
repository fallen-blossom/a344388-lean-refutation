import PackLink
import ALeaf00
import ALeaf01
import ALeaf02
import ALeaf03
import ALeaf04
import ALeaf05
import ALeaf06
import ALeaf07
import ALeaf08
import ALeaf09
import ALeaf10
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def Atiles :List (List (LI×LI)):=[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40]
theorem matchA:Matches Adata recA 0 1293 Atiles:=(matches_cons (s:=0) (n:=32) (m:=1261) eqa0 (matches_cons (s:=32) (n:=32) (m:=1229) eqa1 (matches_cons (s:=64) (n:=32) (m:=1197) eqa2 (matches_cons (s:=96) (n:=32) (m:=1165) eqa3 (matches_cons (s:=128) (n:=32) (m:=1133) eqa4 (matches_cons (s:=160) (n:=32) (m:=1101) eqa5 (matches_cons (s:=192) (n:=32) (m:=1069) eqa6 (matches_cons (s:=224) (n:=32) (m:=1037) eqa7 (matches_cons (s:=256) (n:=32) (m:=1005) eqa8 (matches_cons (s:=288) (n:=32) (m:=973) eqa9 (matches_cons (s:=320) (n:=32) (m:=941) eqa10 (matches_cons (s:=352) (n:=32) (m:=909) eqa11 (matches_cons (s:=384) (n:=32) (m:=877) eqa12 (matches_cons (s:=416) (n:=32) (m:=845) eqa13 (matches_cons (s:=448) (n:=32) (m:=813) eqa14 (matches_cons (s:=480) (n:=32) (m:=781) eqa15 (matches_cons (s:=512) (n:=32) (m:=749) eqa16 (matches_cons (s:=544) (n:=32) (m:=717) eqa17 (matches_cons (s:=576) (n:=32) (m:=685) eqa18 (matches_cons (s:=608) (n:=32) (m:=653) eqa19 (matches_cons (s:=640) (n:=32) (m:=621) eqa20 (matches_cons (s:=672) (n:=32) (m:=589) eqa21 (matches_cons (s:=704) (n:=32) (m:=557) eqa22 (matches_cons (s:=736) (n:=32) (m:=525) eqa23 (matches_cons (s:=768) (n:=32) (m:=493) eqa24 (matches_cons (s:=800) (n:=32) (m:=461) eqa25 (matches_cons (s:=832) (n:=32) (m:=429) eqa26 (matches_cons (s:=864) (n:=32) (m:=397) eqa27 (matches_cons (s:=896) (n:=32) (m:=365) eqa28 (matches_cons (s:=928) (n:=32) (m:=333) eqa29 (matches_cons (s:=960) (n:=32) (m:=301) eqa30 (matches_cons (s:=992) (n:=32) (m:=269) eqa31 (matches_cons (s:=1024) (n:=32) (m:=237) eqa32 (matches_cons (s:=1056) (n:=32) (m:=205) eqa33 (matches_cons (s:=1088) (n:=32) (m:=173) eqa34 (matches_cons (s:=1120) (n:=32) (m:=141) eqa35 (matches_cons (s:=1152) (n:=32) (m:=109) eqa36 (matches_cons (s:=1184) (n:=32) (m:=77) eqa37 (matches_cons (s:=1216) (n:=32) (m:=45) eqa38 (matches_cons (s:=1248) (n:=32) (m:=13) eqa39 (matches_cons (s:=1280) (n:=13) (m:=0) eqa40 (matches_nil Adata recA 1293))))))))))))))))))))))))))))))))))))))))))
theorem widthA:goodWidth Atiles:=width_good Atiles (by decide +kernel)
end A344388.EndToEnd
