# Cryptographic Timestamp Proof — paper_rohrlich-lang-abelian-mixed-tate-periods (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rohrlich-lang-abelian-mixed-tate-periods (v2)`
- **Proof Package Generated:** `2026-12-20 12:54:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `85a4be43d060a371bb40eb18bad5ee3399d8fbe0086d0023f87c8f1ac6854130`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 12:54:38 UTC** (signed by DigiCert, serial `0x3286D3C248FD3B118353900CEF46AD93`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 12:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf` | 804,732 | `ca9b8d2d085531aee887883a018143e2a2624618ca15172e4f4bb108692385a3` |
| `rohrlich_lang_abelian_mixed_tate_periods_v2.tex` | 105,698 | `3ff1f22149bc632f0ff3e21bbcd1b00df75c048c3997cb782b9e9a0eed0763fe` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `85a4be43d060a371bb40eb18bad5ee3399d8fbe0086d0023f87c8f1ac6854130`) at **`2026-12-20 12:54:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf.tsr` certifies `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf` (SHA-256 `ca9b8d2d085531aee887883a018143e2a2624618ca15172e4f4bb108692385a3`) at **`2026-12-20 12:54:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `85a4be43d060a371bb40eb18bad5ee3399d8fbe0086d0023f87c8f1ac6854130`) — **Pending Bitcoin confirmation — submitted 2026-12-20 12:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf.ots` certifies `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf` (SHA-256 `ca9b8d2d085531aee887883a018143e2a2624618ca15172e4f4bb108692385a3`) — **Pending Bitcoin confirmation — submitted 2026-12-20 12:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25353625
- **GitHub:** https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25353625`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rohrlich-lang-abelian-mixed-tate-periods (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf` and `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
