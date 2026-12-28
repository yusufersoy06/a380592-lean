# Tek basamaktan eşit puanlı sezon sayısı

n takımın her biri diğer takımlarla iki maç yapar. Bir galibiyet 3, beraberlik 1, mağlubiyet 0 puan verir. Takımlar ve maçlar ayırt edilir.

n ≥ 2 için m = n−1, q = 4m+1, B = 4^(nm), wᵢ = q^i ve D = ∑ᵢ wᵢ olsun. Takımları sıfırdan başlayarak numaralandırıyoruz.

    Z = ∏_{i<j} (B^(3wᵢ) + B^(wᵢ+wⱼ) + B^(3wⱼ))²
    G = ∑_{j=0}^{n−1} B^(jD)
    a(n) = ⌊ZG / B^(3mD)⌋ mod B

Sağdan sıfırla başlayarak B tabanındaki 3mD numaralı basamağı okuyoruz. n=1 için tek boş sezon vardır.

Her sezonun puanları sᵢ ise Z içinde üssü E = ∑ᵢ sᵢwᵢ olan bir terim elde edilir. Maç başına toplam 2 veya 3 puan dağıtıldığından eşit puan p ancak 2m ile 3m arasında olabilir. Bu aralıkta |sᵢ−p| ≤ 4m < q olur. E=pD eşitliğini q modunda okuyunca ilk takımın puanı p çıkar. İlk terimi çıkarıp q ile bölerek aynı işlemi sürdürünce her takımın p puan aldığı görülür.

G içindeki j numaralı kaydırma, p=3m−j puanını hedefe getirir. n ≥ 3 için n·3^(nm) < B olduğundan alt basamaklardan elde gelmez. n=2 için bu sınır yetmez. Lean bu durumu ayrıca denetler ve sonuç 3 çıkar.

Uygulamada Z ve G oluşturulmaz. Tek bir p seçildiğinde one.cpp kalan maçlarda toplanabilecek puanlara göre ara durumları sınırlar. Aynı puan durumlarını birleştirir. Örneğin ./one 11 27 komutu, 11 takımın da 27 puana ulaştığı sezonları sayar. ./both 11 çıktısında TOTAL 11 satırı tüm ortak puanların toplamıdır.

Lean 4.19.0 basamak eşitliklerini ve hedef sayımlarının toplamını doğrular. C++ kodunun doğruluğu ayrı sayısal kontrollerle sınanmıştır. Bu sonuç her n için hızlı bir hesaplama garantisi vermez.
