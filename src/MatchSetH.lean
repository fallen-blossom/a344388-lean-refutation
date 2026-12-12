import PackLink
import HLeaf00
import HLeaf01
import HLeaf02
import HLeaf03
import HLeaf04
import HLeaf05
import HLeaf06
import HLeaf07
import HLeaf08
import HLeaf09
import HLeaf10
import HLeaf11
import HLeaf12
import HLeaf13
import HLeaf14
import HLeaf15
import HLeaf16
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def Htiles :List (List LI):=[h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65]
theorem matchH:Matches iH recH 0 2110 Htiles:=(matches_cons (s:=0) (n:=32) (m:=2078) eqh0 (matches_cons (s:=32) (n:=32) (m:=2046) eqh1 (matches_cons (s:=64) (n:=32) (m:=2014) eqh2 (matches_cons (s:=96) (n:=32) (m:=1982) eqh3 (matches_cons (s:=128) (n:=32) (m:=1950) eqh4 (matches_cons (s:=160) (n:=32) (m:=1918) eqh5 (matches_cons (s:=192) (n:=32) (m:=1886) eqh6 (matches_cons (s:=224) (n:=32) (m:=1854) eqh7 (matches_cons (s:=256) (n:=32) (m:=1822) eqh8 (matches_cons (s:=288) (n:=32) (m:=1790) eqh9 (matches_cons (s:=320) (n:=32) (m:=1758) eqh10 (matches_cons (s:=352) (n:=32) (m:=1726) eqh11 (matches_cons (s:=384) (n:=32) (m:=1694) eqh12 (matches_cons (s:=416) (n:=32) (m:=1662) eqh13 (matches_cons (s:=448) (n:=32) (m:=1630) eqh14 (matches_cons (s:=480) (n:=32) (m:=1598) eqh15 (matches_cons (s:=512) (n:=32) (m:=1566) eqh16 (matches_cons (s:=544) (n:=32) (m:=1534) eqh17 (matches_cons (s:=576) (n:=32) (m:=1502) eqh18 (matches_cons (s:=608) (n:=32) (m:=1470) eqh19 (matches_cons (s:=640) (n:=32) (m:=1438) eqh20 (matches_cons (s:=672) (n:=32) (m:=1406) eqh21 (matches_cons (s:=704) (n:=32) (m:=1374) eqh22 (matches_cons (s:=736) (n:=32) (m:=1342) eqh23 (matches_cons (s:=768) (n:=32) (m:=1310) eqh24 (matches_cons (s:=800) (n:=32) (m:=1278) eqh25 (matches_cons (s:=832) (n:=32) (m:=1246) eqh26 (matches_cons (s:=864) (n:=32) (m:=1214) eqh27 (matches_cons (s:=896) (n:=32) (m:=1182) eqh28 (matches_cons (s:=928) (n:=32) (m:=1150) eqh29 (matches_cons (s:=960) (n:=32) (m:=1118) eqh30 (matches_cons (s:=992) (n:=32) (m:=1086) eqh31 (matches_cons (s:=1024) (n:=32) (m:=1054) eqh32 (matches_cons (s:=1056) (n:=32) (m:=1022) eqh33 (matches_cons (s:=1088) (n:=32) (m:=990) eqh34 (matches_cons (s:=1120) (n:=32) (m:=958) eqh35 (matches_cons (s:=1152) (n:=32) (m:=926) eqh36 (matches_cons (s:=1184) (n:=32) (m:=894) eqh37 (matches_cons (s:=1216) (n:=32) (m:=862) eqh38 (matches_cons (s:=1248) (n:=32) (m:=830) eqh39 (matches_cons (s:=1280) (n:=32) (m:=798) eqh40 (matches_cons (s:=1312) (n:=32) (m:=766) eqh41 (matches_cons (s:=1344) (n:=32) (m:=734) eqh42 (matches_cons (s:=1376) (n:=32) (m:=702) eqh43 (matches_cons (s:=1408) (n:=32) (m:=670) eqh44 (matches_cons (s:=1440) (n:=32) (m:=638) eqh45 (matches_cons (s:=1472) (n:=32) (m:=606) eqh46 (matches_cons (s:=1504) (n:=32) (m:=574) eqh47 (matches_cons (s:=1536) (n:=32) (m:=542) eqh48 (matches_cons (s:=1568) (n:=32) (m:=510) eqh49 (matches_cons (s:=1600) (n:=32) (m:=478) eqh50 (matches_cons (s:=1632) (n:=32) (m:=446) eqh51 (matches_cons (s:=1664) (n:=32) (m:=414) eqh52 (matches_cons (s:=1696) (n:=32) (m:=382) eqh53 (matches_cons (s:=1728) (n:=32) (m:=350) eqh54 (matches_cons (s:=1760) (n:=32) (m:=318) eqh55 (matches_cons (s:=1792) (n:=32) (m:=286) eqh56 (matches_cons (s:=1824) (n:=32) (m:=254) eqh57 (matches_cons (s:=1856) (n:=32) (m:=222) eqh58 (matches_cons (s:=1888) (n:=32) (m:=190) eqh59 (matches_cons (s:=1920) (n:=32) (m:=158) eqh60 (matches_cons (s:=1952) (n:=32) (m:=126) eqh61 (matches_cons (s:=1984) (n:=32) (m:=94) eqh62 (matches_cons (s:=2016) (n:=32) (m:=62) eqh63 (matches_cons (s:=2048) (n:=32) (m:=30) eqh64 (matches_cons (s:=2080) (n:=30) (m:=0) eqh65 (matches_nil iH recH 2110)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem widthH:goodWidth Htiles:=width_good Htiles (by decide +kernel)
theorem nnH: Htiles.flatten.all (fun x=> decide (0≤x.l))=true:=by
 simp only [Htiles,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,Bool.true_and,hnh0,hnh1,hnh2,hnh3,hnh4,hnh5,hnh6,hnh7,hnh8,hnh9,hnh10,hnh11,hnh12,hnh13,hnh14,hnh15,hnh16,hnh17,hnh18,hnh19,hnh20,hnh21,hnh22,hnh23,hnh24,hnh25,hnh26,hnh27,hnh28,hnh29,hnh30,hnh31,hnh32,hnh33,hnh34,hnh35,hnh36,hnh37,hnh38,hnh39,hnh40,hnh41,hnh42,hnh43,hnh44,hnh45,hnh46,hnh47,hnh48,hnh49,hnh50,hnh51,hnh52,hnh53,hnh54,hnh55,hnh56,hnh57,hnh58,hnh59,hnh60,hnh61,hnh62,hnh63,hnh64,hnh65]
end A344388.EndToEnd
