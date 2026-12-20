# Cryptographic Timestamp Proof — paper_rohrlich-lang-abelian-mixed-tate-periods (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rohrlich-lang-abelian-mixed-tate-periods (v3)`
- **Proof Package Generated:** `2026-12-20 14:13:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `57364de6ddef993ead40196e59351339e7b955c87e993b4a3ddd87a2c1905e18`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 14:13:10 UTC** (signed by DigiCert, serial `0xE3719FB92C81AB4E239E1F74020C0E25`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 14:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf` | 804,253 | `6245b42b8cff4b888bf903903e79945b8cb907afe8c4b2f42fa7558ab4a65e14` |
| `rohrlich_lang_abelian_mixed_tate_periods_v3.tex` | 105,425 | `dd94e863f56e4b46650d1acb24c2589f5d28f4847a2154e185a0457e2ce35607` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `57364de6ddef993ead40196e59351339e7b955c87e993b4a3ddd87a2c1905e18`) at **`2026-12-20 14:13:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf.tsr` certifies `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf` (SHA-256 `6245b42b8cff4b888bf903903e79945b8cb907afe8c4b2f42fa7558ab4a65e14`) at **`2026-12-20 14:13:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `57364de6ddef993ead40196e59351339e7b955c87e993b4a3ddd87a2c1905e18`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf.ots` certifies `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf` (SHA-256 `6245b42b8cff4b888bf903903e79945b8cb907afe8c4b2f42fa7558ab4a65e14`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25453895
- **GitHub:** https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25453895`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rohrlich-lang-abelian-mixed-tate-periods (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf` and `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
